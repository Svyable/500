import Grid
namespace Stitch
open List

private theorem onto {l : List Nat} {n : Nat} (len : l.length = n)
    (m : ∀ i, i<n → i ∈ l) : l.Perm (range n) := by
  have aux {s t : List Nat} (d : s.Nodup) (e : s ⊆ t)
      (h : s.length=t.length) : s.Perm t := by
    induction s generalizing t with
    | nil =>
      have z : t=[] := length_eq_zero_iff.mp h.symm
      rw [z]
    | cons x xs ih =>
      obtain ⟨ne,nd⟩ := nodup_cons.mp d
      have a := e mem_cons_self
      have sub : xs ⊆ t.erase x := fun i b =>
        (mem_erase_of_ne (show i≠x from fun g => ne (g ▸ b))).mpr (e (mem_cons_of_mem _ b))
      have r := ih nd sub (by rw [length_erase_of_mem a];simp at h;omega)
      exact (r.cons x).trans (perm_cons_erase a).symm
  exact (aux nodup_range (fun _ p => m _ (mem_range.mp p)) (by simp [len])).symm

def cell (q c t : Nat) := (q+1)*c+dir q c t

theorem decode (b q c t) (l : t≤q) : row b q (cell q c t) = width b*t+c := by
  have v : dir q c t<q+1 := by unfold dir;split <;> omega
  unfold row cell
  rw [Nat.add_comm _ (dir q c t),Nat.add_mul_div_left _ _ (by omega),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v,Nat.div_eq_of_lt v,Nat.zero_add]
  have d : dir q c (dir q c t)=t := by unfold dir;split <;> omega
  rw [d]

theorem locate {b q i} (l : i<size b q) :
    ∃ c t, c<width b ∧ t≤q ∧ i=width b*t+c := by
  have v : 0<width b := by unfold width;omega
  exact ⟨i%width b,i/width b,Nat.mod_lt _ v,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul v).mpr (by rw [Nat.mul_comm];exact l)),
    by have := Nat.mod_add_div i (width b);omega⟩

theorem rows (b q) :
    ((range (size b q)).map (row b q)).Perm (range (size b q)) := by
  refine onto (by simp) ?_
  intro i l
  obtain ⟨c,t,a,v,rfl⟩ := locate l
  refine mem_map.mpr ⟨cell q c t,mem_range.mpr ?_,decode b q c t v⟩
  have h := Nat.mul_le_mul_left (q+1) a
  rw [Nat.mul_succ] at h
  unfold size cell dir
  rw [Nat.mul_comm (width b)]
  split <;> omega

private theorem inPath {q t s} (v : t≤s) (w : s≤t+1) (l : s≤q) :
    (t,s) ∈ (path q).edges := by
  induction q with
  | zero => simp [path];omega
  | succ q ih =>
    simp only [path,mem_append,mem_cons,not_mem_nil,or_false,Prod.mk.injEq]
    by_cases e : s≤q
    · exact .inl (ih e)
    · omega

private theorem segment {q c k t s} (b j) (a : j≤k)
    (v : t≤s) (w : s≤t+1) (l : s≤q) :
    ((q+1)*j+dir q (c+j) t,(q+1)*j+dir q (c+j) s) ∈ (strip b q c k).edges := by
  have unit (r) : (dir q r t,dir q r s) ∈ (column q r).edges := by
    unfold dir column
    split
    · exact inPath v w l
    · exact mem_map.mpr ⟨(t,s),inPath v w l,by simp⟩
  induction j generalizing c k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    cases k with
    | zero => exact unit c
    | succ k => exact mem_append_left _ (unit c)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [strip]
      apply mem_append_right
      apply mem_cons_of_mem
      apply mem_map.mpr
      refine ⟨_,ih (c:=c+1) (k:=k) (by omega),?_⟩
      dsimp [shift];rw [ca,cb,show c+1+j=c+(j+1) by omega,Nat.mul_succ]
      simp only [Prod.mk.injEq];omega

private theorem link {q c k} (b j) (a : j<k) :
    let t := endrow b q (c+j)
    ((q+1)*j+dir q (c+j) t,(q+1)*(j+1)+dir q (c+(j+1)) t) ∈ (strip b q c k).edges := by
  induction j generalizing c k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [strip,join,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero,cb]
      exact mem_append_right _ mem_cons_self
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [strip]
      apply mem_append_right
      apply mem_cons_of_mem
      apply mem_map.mpr
      refine ⟨_,ih (c:=c+1) (k:=k) (by omega),?_⟩
      dsimp [shift];rw [ca,cb,show c+1+j=c+(j+1) by omega,
        show c+1+(j+1)=c+(j+1+1) by omega]
      simp only [Prod.mk.injEq,Nat.mul_succ];omega

theorem diag {b q i} (h : i<size b q) : (i,i) ∈ (flat b q).edges := by
  obtain ⟨c,t,a,v,rfl⟩ := locate h
  have m : (cell q c t,cell q c t) ∈ (grid b q).edges := by
    simpa [cell,grid] using segment (q:=q) (k:=2*b) (c:=0) (t:=t) (s:=t) b c
      (by unfold width at a;omega) (by omega) (by omega) v
  exact mem_map.mpr ⟨_,m,by dsimp;rw [decode _ _ _ _ v]⟩

theorem stride {b q i} (h : i<width b*q) : (i,i+width b) ∈ (flat b q).edges := by
  obtain ⟨c,t,a,v,e⟩ := locate (q:=q) (b:=b) (i:=i) (by unfold size;rw [Nat.mul_succ];omega)
  have p : t<q := by
    apply Nat.lt_of_not_ge
    intro r
    have := Nat.mul_le_mul_left (width b) r
    omega
  have m : (cell q c t,cell q c (t+1)) ∈ (grid b q).edges := by
    simpa [cell,grid] using segment (q:=q) (k:=2*b) (c:=0) (t:=t) (s:=t+1) b c
      (by unfold width at a;omega) (by omega) (by omega) p
  refine mem_map.mpr ⟨_,m,?_⟩
  dsimp;rw [decode _ _ _ _ v, decode _ _ _ _ p,Nat.mul_succ]
  simp only [Prod.mk.injEq];omega

theorem side {b q c} (v : c<2*b) :
    let i := width b * endrow b q c+c
    (i,i+1) ∈ (flat b q).edges := by
  let t := endrow b q c
  have l : t≤q := by unfold t endrow;split <;> omega
  have m : (cell q c t,cell q (c+1) t) ∈ (grid b q).edges := by
    simpa [cell,grid,t] using link (q:=q) (k:=2*b) (c:=0) b c v
  refine mem_map.mpr ⟨_,m,?_⟩
  dsimp;rw [decode _ _ _ _ l,decode _ _ _ _ l]
  simp [t,Nat.add_assoc]

theorem initial (b q) : Good (flat b q) := by
  have p := stripGood b q 0 (2*b)
  have d := dims b q 0 (2*b)
  have sz : size b q=q+(q+1)*(2*b)+1 := by
    unfold size width;rw [Nat.mul_comm, Nat.mul_succ];omega
  have bd (x) (h : x≤q+(q+1)*(2*b)) : row b q x ≤ size b q-1 := by
    have := (rows b q).mem_iff.mp (mem_map.mpr ⟨x,mem_range.mpr (by omega),rfl⟩)
    have := mem_range.mp this
    omega
  constructor
  · intro e m
    obtain ⟨z,zp,rfl⟩ := mem_map.mp m
    have := p.1 z zp
    exact ⟨bd _ (by omega),bd _ (by omega)⟩
  apply onto
  · have := p.2.length_eq
    simp only [flat,grid,length_map,length_range] at *
    omega
  intro n hn
  change n < size b q-1+(size b q-1)+1 at hn
  apply mem_map.mpr
  by_cases ev : n%2=0
  · exact ⟨_,diag (b:=b) (q:=q) (i:=n/2) (by omega),by dsimp [total];omega⟩
  have eq : size b q=width b*q+width b := by unfold size;rw [Nat.mul_succ]
  unfold width at eq
  by_cases l : n/2<b
  · refine ⟨_,side (q:=q) (b:=b) (c:=n/2) (by omega),?_⟩
    simp [total,endrow,l];omega
  by_cases r : n/2<width b*q+b
  · refine ⟨_,stride (b:=b) (q:=q) (i:=n/2-b) (by omega),?_⟩
    dsimp [total,width];omega
  unfold width at r
  let c := n/2-width b*q
  have h : ¬c<b := by unfold c width;omega
  refine ⟨_,side (q:=q) (b:=b) (c:=c) (by unfold c width;omega),?_⟩
  simp only [total,endrow,ite_eq_right h]
  unfold c width;omega

theorem transpose : Transpose := by
  intro b q
  refine ⟨rows b q,initial b q,?_⟩
  intro x h
  simpa [cell,dir] using decode b q 0 x h
end Stitch
