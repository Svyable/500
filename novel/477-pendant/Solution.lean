import Spec
import Pendant

namespace PendantGraph
open SimpleGraph Pendant
variable {V : Type} {m n : ℕ} {u : ℕ → ℕ}

private def graph (h : Host m u) : SimpleGraph (Label m) where
  Adj x y := (0 < x.val ∧ u x.val = y.val) ∨ (0 < y.val ∧ u y.val = x.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x e
    obtain ⟨r,d⟩ := h.2.1
    obtain ⟨a,b⟩ := e.elim id id
    have := (d x a (by omega)).2
    rw [b] at this
    omega

private theorem hostGraph (h : Host m u) : Graceful (graph h) ∧ Swaps (graph h) := by
  classical
  obtain ⟨r,d⟩ := h.2.1
  refine ⟨?_, u,r,h.1,fun _ _ => Iff.rfl,d,h.2.2⟩
  have conn : (graph h).Connected := by
    refine ((graph h).connected_iff_exists_forall_reachable).mpr ⟨0,?_⟩
    intro i
    refine (measure (fun v : Label m => r v.val)).wf.induction i ?_
    intro x ih
    by_cases e : x.val = 0
    · rw [show x = 0 from Fin.ext e]
    obtain ⟨a,b⟩ := d x (by omega) (by omega)
    let y : Label m := ⟨u x,by omega⟩
    have adj : (graph h).Adj y x := .inr ⟨by omega,rfl⟩
    exact (ih y b).trans adj.reachable
  let edge := fun i : Fin m => s(i.succ,(⟨u i.succ, Nat.lt_succ_of_le
    (d i.succ (by simp) (by omega)).1⟩ : Label m))
  have edges : (graph h).edgeFinset = Finset.univ.image edge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeFinset,mem_edgeSet,Finset.mem_image]
      constructor
      · rintro (⟨a,b⟩|⟨a,b⟩)
        · let k : Fin m := ⟨i.val-1,by omega⟩
          have ek : k.succ = i := Fin.ext (by simp [k]; omega)
          exact ⟨k,Finset.mem_univ _,Sym2.eq_iff.mpr (.inl ⟨ek,Fin.ext
            (show u k.succ = j.val by rw [ek,b])⟩)⟩
        · let k : Fin m := ⟨j.val-1,by omega⟩
          have ek : k.succ = j := Fin.ext (by simp [k]; omega)
          exact ⟨k,Finset.mem_univ _,Sym2.eq_iff.mpr (.inr ⟨ek,Fin.ext
            (show u k.succ = i.val by rw [ek,b])⟩)⟩
      · rintro ⟨k,_,eq⟩
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨by simp,rfl⟩
        · exact .inr ⟨by simp,rfl⟩
  have size : (graph h).edgeFinset.card = m := by
    have lo := conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,Fintype.card_fin,Nat.card_eq_fintype_card,← edgeFinset_card] at lo
    have hi := Finset.card_image_le (s := Finset.univ) (f := edge)
    rw [Finset.card_univ,Fintype.card_fin,← edges] at hi
    omega
  refine ⟨isTree_iff_connected_and_card.mpr ⟨conn,?_⟩,size,?_⟩
  · rw [Nat.card_eq_fintype_card,← edgeFinset_card,size,Nat.card_eq_fintype_card,Fintype.card_fin]
  have wt (i : Fin m) : delta (edge i) = weight u i.succ := by
    change ((i.succ.val : ℤ) - (u i.succ : ℤ)).natAbs = _
    unfold weight
    omega
  rw [edges,Finset.image_image]
  ext z
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply,wt,Finset.mem_Icc]
  constructor
  · rintro ⟨i,rfl⟩
    have := h.2.2 i.succ (by simp) (by omega)
    omega
  rintro ⟨a,b⟩
  obtain ⟨l,t,e⟩ := h.2.2 z a b
  let i : Fin m := ⟨weight u z-1,by omega⟩
  exact ⟨i,by rw [show i.succ.val = weight u z by simp [i];omega,e]⟩

/-- The rank and involution certificate already implies ordinary gracefulness. -/
theorem Swaps.graceful {H : SimpleGraph (Label m)} (sw : Swaps H) : Graceful H := by
  obtain ⟨u,r,z,e,d,w⟩ := sw
  have host : Host m u := ⟨z,⟨r,d⟩,w⟩
  have eq : H = graph host := by ext x y;exact e x y
  rw [eq]
  exact (hostGraph host).1

private theorem sorted [Fintype V] (G : SimpleGraph V) (h : G.IsTree) (r : V)
    (hn : Fintype.card V = n+1) : ∃ s : Label n ≃ V, s 0 = r ∧ Earlier G s := by
  let b := (Fintype.equivFinOfCardEq hn).symm
  let f := fun i => G.dist (b i) r
  let s := (Tuple.sort f).trans b
  have mono : Monotone (fun i => G.dist (s i) r) := Tuple.monotone_sort f
  have zero : s 0 = r := by
    have t := mono (show (0 : Label n) ≤ s.symm r from Fin.zero_le _)
    simp only [s.apply_symm_apply,dist_self] at t
    exact h.connected.dist_eq_zero_iff.mp (by omega)
  refine ⟨s,zero,fun i => ?_⟩
  have near (v : V) (ne : v ≠ r) : ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
    obtain ⟨p,eq⟩ := h.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => contradiction
    | cons a p =>
      rw [Walk.length_cons] at eq
      exact ⟨_,a,by have := G.dist_le p;omega⟩
  obtain ⟨w,a,d⟩ := near (s i.succ) (by rw [← zero];exact s.injective.ne (by simp))
  refine ⟨s.symm w,?_,by rwa [s.apply_symm_apply]⟩
  by_contra! bad
  have t := mono bad
  dsimp only at t
  rw [s.apply_symm_apply] at t
  omega

private theorem encode {G : SimpleGraph V} {s : Label n ≃ V} (hs : Earlier G s) :
    ∃ p : ℕ → ℕ, (∀ i, i<n → p i ≤ i) ∧
      ∀ i : Fin n, G.Adj (s i.succ) (s (if p i = i then 0 else
        (⟨min (p i + 1) n, by omega⟩ : Label n))) := by
  choose q l a using hs
  let p := fun i => if hi : i<n then
    if (q ⟨i,hi⟩).val = 0 then i else (q ⟨i,hi⟩).val - 1 else 0
  have le (i : Fin n) : p i ≤ i := by
    have t : (q i).val < i.val+1 := l i
    simp only [p,dite_eq_left i.isLt,Fin.mk_val]
    split <;> omega
  refine ⟨p,fun i hi => le ⟨i,hi⟩,fun i => ?_⟩
  convert a i using 2
  apply Fin.ext
  have t : (q i).val < i.val+1 := l i
  simp only [p,dite_eq_left i.isLt,Fin.mk_val]
  (repeat' split) <;> simp <;> omega

private theorem place {G : SimpleGraph V} (h : G.IsTree) (s : Label n ≃ V)
    {p f : ℕ → ℕ} (hp : ∀ i, i<n → p i ≤ i)
    (adj : ∀ i : Fin n, G.Adj (s i.succ)
      (s (if p i = i then 0 else (⟨min (p i + 1) n, by omega⟩ : Label n))))
    (C : Completion n m p f u) :
    ∃ j : V ↪ Label m, j (s 0) = 0 ∧ (∀ i : Fin n, (j (s i.succ)).val = f i) ∧
      StrictMono (j ∘ s) ∧ ∀ v w, G.Adj v w ↔ (graph C.1).Adj (j v) (j w) := by
  let g : Label n → Label m := Fin.cases 0 (fun i => ⟨f i, Nat.lt_succ_of_le (C.2.1 i i.isLt).2.1⟩)
  have atS (i : Fin n) : (g i.succ).val = f i := by simp [g]
  have mono : StrictMono g := by
    intro i k e
    change i.val < k.val at e
    induction k using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ e)
    | succ k =>
      apply Fin.lt_def.mpr
      rw [atS]
      induction i using Fin.cases with
      | zero => exact (C.2.1 k k.isLt).1
      | succ i =>
        rw [atS]
        exact C.2.2.1 _ _ (Nat.lt_of_succ_lt_succ e) k.isLt
  let j : V ↪ Label m := s.symm.toEmbedding.trans ⟨g,mono.injective⟩
  have js (i) : j (s i) = g i := by simp [j]
  refine ⟨j,by rw [js];rfl,fun i => by rw [js,atS],?_,?_⟩
  · simpa only [show j ∘ s = g from funext js] using mono
  let K := (graph C.1).comap j
  have conn : (G ⊓ K).Connected := by
    refine ((G ⊓ K).connected_iff_exists_forall_reachable).mpr ⟨s 0,?_⟩
    intro v
    obtain ⟨i,rfl⟩ := s.surjective v
    refine (measure (fun t : Label n => t.val)).wf.induction (C := fun z => (G ⊓ K).Reachable (s 0) (s z)) i ?_
    intro t ih
    induction t using Fin.cases with
    | zero => exact Reachable.rfl
    | succ i =>
      let k : Label n := if p i = i then 0 else ⟨min (p i + 1) n,by omega⟩
      have le := hp i i.isLt
      have lt : k.val < i.succ.val := by unfold k;split <;> simp; omega
      have a : (G ⊓ K).Adj (s i.succ) (s k) := by
        refine ⟨adj i,Or.inl ?_⟩
        rw [js,js,atS]
        obtain ⟨l,_,e⟩ := C.2.1 i i.isLt
        refine ⟨l,?_⟩
        rw [e]
        unfold k
        split
        · rfl
        · let t : Fin n := ⟨p i,by omega⟩
          rw [show (⟨min (p i + 1) n,by omega⟩ : Label n) = t.succ from
            Fin.ext (by simp [t];omega),atS]
      exact (ih k lt).trans a.symm.reachable
  have le : G ≤ K := le_trans ((isTree_iff_minimal_connected.mp h).2 conn inf_le_left) inf_le_right
  have ac : K.IsAcyclic := IsAcyclic.of_comap j (hostGraph C.1).1.1.isAcyclic
  have ge : K ≤ G := (isTree_iff_maximal_isAcyclic.mp h).2.2 ac le
  exact fun _ _ => ⟨fun a => le a,fun a => ge a⟩

private theorem shape {G : SimpleGraph V} (s : Label n ≃ V)
    {p f : ℕ → ℕ} (hp : ∀ i, i<n → p i ≤ i)
    (C : Completion n m p f u) (A : Arms n m p f u)
    (j : V ↪ Label m) (zero : j (s 0) = 0)
    (js : ∀ i : Fin n, (j (s i.succ)).val = f i)
    (ind : ∀ v w, G.Adj v w ↔ (graph C.1).Adj (j v) (j w)) :
    Shape G (s 0) (graph C.1) j := by
  let H := graph C.1
  have spoke (x : Label m) : H.Adj x 0 ↔ 0 < x.val ∧ u x.val = 0 := by
    change ((0 < x.val ∧ u x.val = 0) ∨ (0 < (0:ℕ) ∧ u 0 = x.val)) ↔ _
    simp
  have off (i : Fin n) : ¬ G.Adj (s i.succ) (s 0) ↔ p i < i := by
    rw [ind,zero,spoke,js]
    obtain ⟨a,_,e⟩ := C.2.1 i i.isLt
    have l := hp i i.isLt
    have t := (C.2.1 (p i) (by omega)).1
    rw [e]
    split <;> omega
  let I := {i : Fin n // p i < i}
  let val : I → V := fun i => s i.val.succ
  let v : I → Far G (s 0) := fun i => ⟨val i,s.injective.ne (by simp),(off i).mpr i.property⟩
  have bij : Function.Bijective v := by
    constructor
    · intro i k e
      exact Subtype.ext (Fin.succ_injective _ (s.injective (congrArg Subtype.val e)))
    rintro ⟨x,hx,nadj⟩
    obtain ⟨i,rfl⟩ := s.surjective x
    induction i using Fin.cases with
    | zero => contradiction
    | succ i => exact ⟨⟨i,(off i).mp nadj⟩,rfl⟩
  let idx := (Equiv.ofBijective v bij).symm
  have out (x : Label m) : x ∉ Set.range j ↔ 0 < x.val ∧ ∀ i, i<n → x.val ≠ f i := by
    constructor
    · intro e
      refine ⟨Nat.pos_of_ne_zero (fun t => e ⟨s 0,zero.trans (Fin.ext t.symm)⟩),?_⟩
      intro i a eq
      exact e ⟨s (Fin.succ ⟨i,a⟩),Fin.ext ((js ⟨i,a⟩).trans eq.symm)⟩
    rintro ⟨a,b⟩ ⟨y,rfl⟩
    obtain ⟨i,rfl⟩ := s.surjective y
    induction i using Fin.cases with
    | zero => rw [zero] at a;exact Nat.lt_irrefl 0 a
    | succ i => exact b i i.isLt (js i)
  let d := fun i : ℕ => f i - f (p i)
  let tip : I → Label m := fun i => ⟨d i.val, Nat.lt_succ_of_le (A.1 i.val i.val.isLt i.property).2.1⟩
  let mid : I → Label m := fun i => ⟨u (tip i),Nat.lt_succ_of_le
    ((C.1.2.1.choose_spec _ (A.1 i.val i.val.isLt i.property).1 ((A.1 i.val i.val.isLt i.property).2.1)).1)⟩
  have pair (i : I) : tip i ∉ Set.range j ∧ mid i ∉ Set.range j ∧
      H.Adj (tip i) (mid i) ∧ H.Adj (mid i) 0 ∧ ¬ H.Adj (tip i) 0 := by
    obtain ⟨a,_,b,c,e⟩ := A.1 i.val i.val.isLt i.property
    have o := (out (tip i)).mpr ⟨a,b⟩
    have pos : 0 < (mid i).val := by
      change 0 < u (f i.val - f (p i.val))
      omega
    exact ⟨o,(out _).mpr ⟨pos,(C.2.2.2 (tip i) (by omega) ((out _).mp o).2).2⟩,
      .inl ⟨a,rfl⟩,(spoke _).mpr ⟨pos,e⟩,fun t => pos.ne' ((spoke _).mp t).2⟩
  have distinct (i k : I) (lt : i.val.val < k.val.val) :
      tip i ≠ tip k ∧ mid i ≠ mid k := by
    have t := A.2.1 _ _ lt k.val.isLt i.property k.property
    exact ⟨fun e => t.1 (congrArg Fin.val e),fun e => t.2 (congrArg Fin.val e)⟩
  have both (i k : I) (e : tip i = tip k ∨ mid i = mid k) : i=k := by
    rcases lt_trichotomy i.val.val k.val.val with l|l|l
    · exact False.elim (e.elim (distinct i k l).1 (distinct i k l).2)
    · exact Subtype.ext (Fin.ext l)
    exact False.elim (e.elim (distinct k i l).1.symm (distinct k i l).2.symm)
  have exhaust (x : Label m) (o : x ∉ Set.range j) (ne : u x ≠ 0) : ∃ i, x=tip i := by
    obtain ⟨i,a,c,e⟩ := A.2.2 x (by omega) ((out _).mp o).2 ne
    exact ⟨⟨⟨i,a⟩,c⟩,Fin.ext e⟩
  refine ⟨zero,ind,⟨tip ∘ idx,fun _ _ e => idx.injective (both _ _ (.inl e))⟩,
    ⟨mid ∘ idx,fun _ _ e => idx.injective (both _ _ (.inr e))⟩,fun i => pair (idx i),?_,?_⟩
  · intro x ox y a
    by_cases z : y = 0
    · exact .inl z
    right
    have py : 0 < y.val := Nat.pos_of_ne_zero (fun e => z (Fin.ext e))
    rcases a with ⟨_,e⟩|⟨_,e⟩
    · obtain ⟨i,rfl⟩ := exhaust x ox (by omega)
      obtain ⟨k,rfl⟩ := idx.surjective i
      exact ⟨k,.inl ⟨rfl,Fin.ext e.symm⟩⟩
    have oy : y ∉ Set.range j := by
      rintro ⟨w,rfl⟩
      obtain ⟨i,rfl⟩ := s.surjective w
      induction i using Fin.cases with
      | zero => exact z zero
      | succ i =>
        rw [js,(C.2.1 i i.isLt).2.2] at e
        have t := (out _).mp ox
        have := hp i i.isLt
        split at e
        · omega
        · exact t.2 (p i) (by omega) e.symm
    have := ((out _).mp ox).1
    obtain ⟨i,rfl⟩ := exhaust y oy (by omega)
    obtain ⟨k,rfl⟩ := idx.surjective i
    exact ⟨k,.inr ⟨Fin.ext e.symm,rfl⟩⟩
  · intro x ox a
    obtain ⟨i,rfl⟩ := exhaust x ox (fun e => a ((spoke _).mpr ⟨((out _).mp ox).1,e⟩))
    obtain ⟨k,rfl⟩ := idx.surjective i
    exact ⟨k,rfl⟩
theorem ordered (G : SimpleGraph V) (h : G.IsTree) (s : Label n ≃ V)
    (hs : Earlier G s) (hm : 6*(n*n) ≤ m) :
    ∃ (H : SimpleGraph (Label m)) (j : V ↪ Label m),
      Graceful H ∧ Shape G (s 0) H j ∧ StrictMono (j ∘ s) ∧ Swaps H := by
  obtain ⟨p,hp,adj⟩ := encode hs
  obtain ⟨f,u,C,A⟩ := pendantCompletion n m p hp hm
  obtain ⟨j,z,js,mono,ind⟩ := place h s hp adj C
  exact ⟨graph C.1,j,(hostGraph C.1).1,shape s hp C A j z js ind,mono,(hostGraph C.1).2⟩

theorem complete [Fintype V] (G : SimpleGraph V) (h : G.IsTree) (r : V)
    (hm : 6*((Fintype.card V - 1)*(Fintype.card V - 1)) ≤ m) :
    ∃ (H : SimpleGraph (Label m)) (j : V ↪ Label m),
      Graceful H ∧ Shape G r H j ∧ Swaps H := by
  let n := Fintype.card V - 1
  have hn : Fintype.card V = n+1 := by
    have := Fintype.card_pos_iff.mpr ⟨r⟩
    unfold n
    omega
  obtain ⟨s,z,hs⟩ := sorted G h r hn
  obtain ⟨H,j,g,t,_,w⟩ := ordered G h s hs hm
  exact ⟨H,j,g,z ▸ t,w⟩

#print axioms ordered
#print axioms complete
end PendantGraph
