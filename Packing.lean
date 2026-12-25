module
public import Std

@[expose] public section

/-! Simultaneous insertions for Erdős 600. Edges are stored in either
orientation. A list covering the pages witnesses a cardinal upper bound,
without needing an enumeration or order on the ambient vertex type. -/
namespace Erdos600
variable {V : Type} {G : V → V → Prop} {M : List (V × V)} {r : Nat}

def Ends (e : V × V) (x y : V) : Prop :=
  (e.1 = x ∧ e.2 = y) ∨ (e.2 = x ∧ e.1 = y)

def Inc (e : V × V) (x : V) : Prop := ∃ y, Ends e x y

def Sep (e f : V × V) : Prop := ∀ x, Inc e x → Inc f x → False

def Page (G : V → V → Prop) (x y z : V) : Prop := G x z ∧ G y z

def Book (G : V → V → Prop) (r : Nat) (x y : V) : Prop :=
  (∃ z, Page G x y z) ∧
  ∃ L : List V, L.length ≤ r ∧ ∀ z, Page G x y z → z ∈ L

def Eligible (G : V → V → Prop) (r : Nat) (e : V × V) : Prop :=
  ∀ x y, Ends e x y → x ≠ y ∧ ¬ G x y ∧ Book G r x y

def New (M : List (V × V)) (x y : V) : Prop := ∃ e ∈ M, Ends e x y

def Insert (G : V → V → Prop) (M : List (V × V)) (x y : V) : Prop :=
  G x y ∨ New M x y

def Clash (G : V → V → Prop) (e f : V × V) : Prop :=
  ∃ x y z w, Ends e x y ∧ Ends f z w ∧ G x z ∧ G y z ∧ G x w

private theorem flip {e : V × V} {x y : V} (h : Ends e x y) : Ends e y x := by
  rcases h with h | h
  · exact .inr h.symm
  · exact .inl h.symm

private theorem trim (L : List V) (hm : M.Pairwise Sep) :
    ∃ T : List (V × V), T.Sublist M ∧ M.length ≤ T.length + L.length ∧
      ∀ e ∈ T, ∀ z ∈ L, ¬ Inc e z := by
  classical
  induction M generalizing L with
  | nil => exact ⟨[], .refl _, by simp, by simp⟩
  | cons e M ih =>
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp hm
    by_cases h : ∃ z ∈ L, Inc e z
    · obtain ⟨z,hz,he⟩ := h
      obtain ⟨T,sub,len,ok⟩ := ih (L.erase z) ht
      refine ⟨T, sub.cons _, ?_, ?_⟩
      · rw [List.length_erase_of_mem hz] at len
        have pos : 0 < L.length := List.length_pos_of_mem hz
        simp only [List.length_cons]
        omega
      · intro f hf w hw hi
        by_cases eq : w = z
        · subst w
          exact hs f (sub.subset hf) z he hi
        exact ok f hf w ((List.mem_erase_of_ne eq).mpr hw) hi
    · obtain ⟨T,sub,len,ok⟩ := ih L ht
      refine ⟨e :: T, sub.cons₂ _, by simp only [List.length_cons]; omega, ?_⟩
      intro f hf z hz hi
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h ⟨z,hz,hi⟩
      exact ok f hf z hz hi

private theorem select (hm : M.Pairwise Sep) (he : ∀ e ∈ M, Eligible G r e) :
    ∃ T : List (V × V), T.Sublist M ∧ M.length ≤ (r+1)*T.length ∧
      T.Pairwise (fun e f => ¬ Clash G e f) := by
  induction M using (measure List.length).wf.induction with
  | h M ih =>
    cases M with
    | nil => exact ⟨[], .refl _, by simp, .nil⟩
    | cons e M =>
      obtain ⟨L,hl,hp⟩ := (he e (by simp) _ _ (.inl ⟨rfl,rfl⟩)).2.2.2
      obtain ⟨U,sub,len,ok⟩ := trim L (List.pairwise_cons.mp hm).2
      have lt : U.length < (e :: M).length := by
        simp only [List.length_cons]; exact Nat.lt_succ_of_le sub.length_le
      obtain ⟨T,st,sz,good⟩ := ih U lt
        ((List.pairwise_cons.mp hm).2.sublist sub)
        (fun f hf => he f (List.mem_cons_of_mem _ (sub.subset hf)))
      refine ⟨e :: T, (st.trans sub).cons₂ _, ?_, List.pairwise_cons.mpr ⟨?_,good⟩⟩
      · simp only [List.length_cons, Nat.mul_succ]; omega
      · rintro f hf ⟨x,y,z,w,hxy,hzw,hx,hy,_⟩
        apply ok f (st.subset hf) z _ ⟨w,hzw⟩
        apply hp
        rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨hx,hy⟩
        · exact ⟨hy,hx⟩

private theorem together {R : (V × V) → (V × V) → Prop}
    (h : M.Pairwise R) {e f} (he : e ∈ M) (hf : f ∈ M) :
    e = f ∨ R e f ∨ R f e := by
  induction M with
  | nil => simp at he
  | cons a M ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp he with rfl | htE <;>
      rcases List.mem_cons.mp hf with rfl | htF
    · exact .inl rfl
    · exact .inr (.inl (ha _ htF))
    · exact .inr (.inr (ha _ htE))
    exact ih ht htE htF

private theorem unique (hm : M.Pairwise Sep) {x y z : V}
    (hy : New M x y) (hz : New M x z) : y = z := by
  obtain ⟨e,he,ey⟩ := hy
  obtain ⟨f,hf,fz⟩ := hz
  rcases together hm he hf with rfl | h | h
  · rcases ey with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases fz with ⟨c,d⟩ | ⟨c,d⟩
    · exact b.symm.trans d
    · exact b.symm.trans (c.trans (a.symm.trans d))
    · exact b.symm.trans (c.trans (a.symm.trans d))
    · exact b.symm.trans d
  · exact (h x ⟨y,ey⟩ ⟨z,fz⟩).elim
  exact (h x ⟨z,fz⟩ ⟨y,ey⟩).elim

private theorem reverseNew {x y : V} (h : New M x y) : New M y x := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,flip h⟩

private theorem cross (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (hc : M.Pairwise (fun e f => ¬ Clash G e f))
    (he : ∀ e ∈ M, Eligible G r e) {x y z w : V}
    (xy : G x y) (xz : New M x z) (yz : G y z) (xw : G x w) (yw : New M y w) :
    False := by
  obtain ⟨e,em,ez⟩ := xz
  obtain ⟨f,fm,fw⟩ := yw
  rcases together hc em fm with eq | h | h
  · subst f
    have ne := (he e em x z ez).2.1
    by_cases a : x = y
    · subst y; exact irr x xy
    rcases ez with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases fw with ⟨c,d⟩ | ⟨c,d⟩
    · exact irr y ((a.symm.trans c) ▸ xy)
    · exact ne ((b.symm.trans c).symm ▸ xy)
    · exact ne ((b.symm.trans c).symm ▸ xy)
    · exact irr y ((a.symm.trans c) ▸ xy)
  · exact h ⟨x,z,y,w,ez,fw,xy,sym yz,xw⟩
  exact h ⟨y,w,x,z,fw,ez,sym xy,sym xw,yz⟩

private theorem oldBook (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (hm : M.Pairwise Sep) (hc : M.Pairwise (fun e f => ¬ Clash G e f))
    (he : ∀ e ∈ M, Eligible G r e) {x y : V}
    (xy : G x y) (old : Book G (r-1) x y) (hr : 1 ≤ r) :
    Book (Insert G M) r x y := by
  obtain ⟨⟨a,ax,ay⟩,L,hl,hp⟩ := old
  refine ⟨⟨a,.inl ax,.inl ay⟩,?_⟩
  have classify (z : V) (hz : Page (Insert G M) x y z) (hn : z ∉ L) :
      (New M x z ∧ G y z) ∨ (G x z ∧ New M y z) := by
    rcases hz with ⟨xz | xz, yz | yz⟩
    · exact (hn (hp z ⟨xz,yz⟩)).elim
    · exact .inr ⟨xz,yz⟩
    · exact .inl ⟨xz,yz⟩
    · have eq := unique hm (reverseNew xz) (reverseNew yz)
      exact (irr y (eq ▸ xy)).elim
  by_cases h : ∃ z, Page (Insert G M) x y z ∧ z ∉ L
  · obtain ⟨z,hz,nz⟩ := h
    refine ⟨z :: L, by simp only [List.length_cons]; omega, ?_⟩
    intro w hw
    by_cases nw : w ∈ L
    · exact List.mem_cons_of_mem _ nw
    apply List.mem_cons.mpr
    left
    rcases classify z hz nz with ⟨xz,yz⟩ | ⟨xz,yz⟩ <;>
      rcases classify w hw nw with ⟨xw,yw⟩ | ⟨xw,yw⟩
    · exact unique hm xw xz
    · exact (cross irr sym hc he xy xz yz xw yw).elim
    · exact (cross irr sym hc he xy xw yw xz yz).elim
    · exact unique hm yw yz
  refine ⟨L,by omega,?_⟩
  intro z hz
  exact Classical.byContradiction fun nz => h ⟨z,hz,nz⟩

/-- At least one in every r+1 candidates survives. Every old and new edge
in the resulting graph lies in at least one and at most r triangles. -/
theorem simultaneous (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (hr : 2 ≤ r) (old : ∀ x y, G x y → Book G (r-1) x y)
    (hm : M.Pairwise Sep) (he : ∀ e ∈ M, Eligible G r e) :
    ∃ T : List (V × V), T.Sublist M ∧ M.length ≤ (r+1)*T.length ∧
      (∀ x, ¬ Insert G T x x) ∧ (∀ x y, Insert G T x y → Insert G T y x) ∧
      ∀ x y, Insert G T x y → Book (Insert G T) r x y := by
  obtain ⟨T,sub,sz,hc⟩ := select hm he
  have ht := hm.sublist sub
  have et : ∀ e ∈ T, Eligible G r e := fun e h => he e (sub.subset h)
  have it : ∀ x, ¬ Insert G T x x := by
    rintro x (hx | ⟨e,em,ex⟩)
    · exact irr x hx
    exact (et e em x x ex).1 rfl
  refine ⟨T,sub,sz,it,fun _ _ h => h.imp sym reverseNew,?_⟩
  intro x y h
  rcases h with xy | xy
  · exact oldBook irr sym ht hc et xy (old x y xy) (by omega)
  have b : Book G r x y := by
    obtain ⟨e,em,ex⟩ := xy
    exact (et e em x y ex).2.2
  obtain ⟨⟨z,hx,hy⟩,L,hl,hp⟩ := b
  refine ⟨⟨z,.inl hx,.inl hy⟩,L,hl,?_⟩
  rintro w ⟨xw,yw⟩
  apply hp
  rcases xw with xw | xw
  · rcases yw with yw | yw
    · exact ⟨xw,yw⟩
    exact (irr x (unique ht yw (reverseNew xy) ▸ xw)).elim
  exact (it y (unique ht xw xy ▸ yw)).elim

#print axioms simultaneous
end Erdos600
