import BalancedCore

/-! # General Sidon repair by exact leaf and cycle-opening steps

A leafless residual has exactly two neighbors at every vertex. Two
shared labels suffice to branch on any certificate. Both branches
strictly reduce the state. A finite repair tree proves the optimal
budget for every mixed collision graph, then the midpoint reduction
gives the full insertion optimum.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair
open SidonPairLocation

/-- In a leafless residual the predecessor choice is a permutation:
there is exactly one incoming and one outgoing neighbor at each
certificate, and the two neighbors are distinct. -/
theorem nonleaf_two_neighbors {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup)
    (hcore : ¬ ∃ p ∈ L, Leaf L p) (p : Triple) (hp : p ∈ L) :
    ∃ q ∈ L, ∃ r ∈ L, q ≠ r ∧ Adjacent p q ∧ Adjacent p r ∧
      (∀ s ∈ L, Adjacent p s → s = q ∨ s = r) := by
  classical
  have hin := nonleaf_has_predecessor hA hx L hv hcore
  let pred : Triple → Triple := fun t =>
    if ht : t ∈ L then Classical.choose (hin t ht) else t
  have hs (t : Triple) (ht : t ∈ L) :
      pred t ∈ L ∧ pred t ≠ t ∧ Forward (pred t) t := by
    have hh := Classical.choose_spec (hin t ht)
    simpa [pred, ht] using hh
  have hi : ∀ t ∈ L, ∀ u ∈ L, pred t = pred u → t = u := by
    intro t ht u hu he
    have htf := (hs t ht).2.2
    have huf := (hs u hu).2.2
    rw [← he] at huf
    exact forward_unique hA hx (hv t ht) (hv u hu) htf huf
  have hm : (L.map pred).Nodup := nodup_map_inj hi hn
  have hsurj (t : Triple) (ht : t ∈ L) :
      ∃ u ∈ L, pred u = t := by
    apply Classical.byContradiction
    intro hno
    have hsub : L.map pred ⊆ L.erase t := by
      intro u hu
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hu
      have hne : u ≠ t := fun h => hno ⟨w, hw, he.trans h⟩
      exact (List.mem_erase_of_ne hne).mpr (he ▸ (hs w hw).1)
    have hlen := hm.length_le_of_subset hsub
    rw [List.length_map, List.length_erase_of_mem ht] at hlen
    have hpos := List.length_pos_of_mem ht
    omega
  obtain ⟨q,hq,hqe⟩ := hsurj p hp
  let r := pred p
  have hr : r ∈ L := (hs p hp).1
  have hpr : Adjacent p r := by
    apply (adjacent_iff_forward hA hx (hv p hp) (hv r hr)).mpr
    exact ⟨(hs p hp).2.1.symm, Or.inr (hs p hp).2.2⟩
  have hqf : Forward p q := by
    rw [← hqe]
    exact (hs q hq).2.2
  have hpq : Adjacent p q := by
    apply (adjacent_iff_forward hA hx (hv p hp) (hv q hq)).mpr
    exact ⟨fun he => (hs q hq).2.1 (hqe.trans he), Or.inl hqf⟩
  have hall (s : Triple) (hsl : s ∈ L) (hps : Adjacent p s) :
      s = q ∨ s = r := by
    rcases ((adjacent_iff_forward hA hx (hv p hp) (hv s hsl)).mp hps).2 with hf | hf
    · exact Or.inl (forward_unique hA hx (hv s hsl) (hv q hq) hf hqf)
    · obtain ⟨t,ht,hte⟩ := hsurj s hsl
      have htf := (hs t ht).2.2
      rw [hte] at htf
      have he := forward_unique hA hx (hv t ht) (hv p hp) htf hf
      exact Or.inr (hte.symm.trans (congrArg pred he))
  have hqr : q ≠ r := by
    intro he
    apply hcore
    refine ⟨p,hp,?_⟩
    intro s hsl t htl hps hpt
    have hsr : s = r := (hall s hsl hps).elim (fun h => h.trans he) id
    have htr : t = r := (hall t htl hpt).elim (fun h => h.trans he) id
    exact hsr.trans htr.symm
  exact ⟨q,hq,r,hr,hqr,hpq,hpr,hall⟩

/-- A shared label hits exactly its two certificates in a valid list. -/
theorem shared_label_exact {A : List Nat} {x : Nat} (hA : IsSidon A)
    (hx : x ∉ A) (L : List Triple) (hv : ∀ t ∈ L, Valid A x t)
    {p q : Triple} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    {v : Nat} (hvp : Hits v p) (hvq : Hits v q) {s : Triple} (hsl : s ∈ L) :
    Hits v s ↔ s = p ∨ s = q := by
  constructor
  · intro hvs
    by_cases hsp : s = p
    · exact Or.inl hsp
    · by_cases hsq : s = q
      · exact Or.inr hsq
      · have hn : ([p,q,s] : List Triple).Nodup := by
          simp [hpq, Ne.symm hsp, Ne.symm hsq]
        have hvalid : ∀ t ∈ ([p,q,s] : List Triple), Valid A x t := by
          intro t ht
          simp at ht
          rcases ht with he | he | he
          · exact he.symm ▸ hv p hp
          · exact he.symm ▸ hv q hq
          · exact he.symm ▸ hv s hsl
        have hh : ∀ t ∈ ([p,q,s] : List Triple),
            t.head ∈ ([v] : List Nat) ∨ t.lo ∈ ([v] : List Nat) ∨ t.hi ∈ ([v] : List Nat) := by
          intro t ht
          simp at ht
          have hvt : Hits v t := by
            rcases ht with he | he | he
            · exact he.symm ▸ hvp
            · exact he.symm ▸ hvq
            · exact he.symm ▸ hvs
          simpa [Hits] using hvt
        have hb := cover_bound hA hx [v] [p,q,s] hn hvalid hh
        simp at hb
  · rintro (rfl | rfl)
    · exact hvp
    · exact hvq

/-- A two-way choice dominates every possible label hitting the pivot. -/
def SplitChoice (L : List Triple) (p : Triple) (v w : Nat) : Prop :=
  p ∈ L ∧ Hits v p ∧ Hits w p ∧
    ∀ u, Hits u p →
      (∀ s ∈ L, Hits u s → Hits v s) ∨
      (∀ s ∈ L, Hits u s → Hits w s)

theorem two_neighbor_choice {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ t ∈ L, Valid A x t)
    {p q r : Triple} (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L)
    (hqr : q ≠ r) (hpq : Adjacent p q) (hpr : Adjacent p r)
    (hall : ∀ s ∈ L, Adjacent p s → s = q ∨ s = r) :
    ∃ v w, Hits v q ∧ Hits w r ∧ SplitChoice L p v w := by
  obtain ⟨hpq,v,hvp,hvq⟩ := hpq
  obtain ⟨hpr,w,hwp,hwr⟩ := hpr
  refine ⟨v,w,hvq,hwr,hp,hvp,hwp,?_⟩
  intro u hup
  by_cases hur : Hits u r
  · right
    intro s hsl hus
    rcases (shared_label_exact hA hx L hv hp hr hpr hup hur hsl).mp hus with he | he
    · exact he.symm ▸ hwp
    · exact he.symm ▸ hwr
  · left
    intro s hsl hus
    by_cases he : s = p
    · exact he.symm ▸ hvp
    · rcases hall s hsl ⟨Ne.symm he,u,hup,hus⟩ with he' | he'
      · exact he'.symm ▸ hvq
      · exact (hur (he' ▸ hus)).elim

private theorem residual_exchange {L : List Triple} {D : List Nat} {u v : Nat}
    (hc : Covers D L) (_hu : u ∈ D)
    (hd : ∀ s ∈ L, Hits u s → Hits v s) :
    Covers (D.erase u) (avoid v L) := by
  intro s hsl
  obtain ⟨hs,hno⟩ := (mem_avoid v L s).mp hsl
  obtain ⟨w,hw,hws⟩ := hc s hs
  have hne : w ≠ u := fun he => hno (hd s hs (he ▸ hws))
  exact ⟨w,(List.mem_erase_of_ne hne).mpr hw,hws⟩

private theorem extend_budget {L : List Triple} {v k : Nat}
    (h : Budget (avoid v L) k) : Budget L (k+1) := by
  obtain ⟨D,hD,hc⟩ := h
  refine ⟨v :: D,by simp only [List.length_cons]; omega,?_⟩
  intro s hs
  by_cases hh : Hits v s
  · exact ⟨v,List.mem_cons_self,hh⟩
  · obtain ⟨u,hu,hus⟩ := hc s ((mem_avoid v L s).mpr ⟨hs,hh⟩)
    exact ⟨u,List.mem_cons_of_mem _ hu,hus⟩

/-- Exact cycle-opening budget identity; no arbitrary greedy-edge
assumption is made. It suffices to try the two shared labels. -/
theorem split_budget_iff {L : List Triple} {p : Triple} {v w : Nat}
    (hchoice : SplitChoice L p v w) (k : Nat) :
    Budget L (k+1) ↔ Budget (avoid v L) k ∨ Budget (avoid w L) k := by
  constructor
  · rintro ⟨D,hD,hc⟩
    obtain ⟨u,hu,hup⟩ := hc p hchoice.1
    have hlen := List.length_erase_of_mem hu
    rcases hchoice.2.2.2 u hup with hd | hd
    · exact Or.inl ⟨D.erase u,by omega,residual_exchange hc hu hd⟩
    · exact Or.inr ⟨D.erase u,by omega,residual_exchange hc hu hd⟩
  · rintro (h | h)
    · exact extend_budget h
    · exact extend_budget h

/-- Removing an edge from a leafless core makes the other neighbor
of its endpoint a leaf in the residual. -/
theorem opening_exposes_leaf {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup)
    (hcore : ¬ ∃ p ∈ L, Leaf L p)
    {p q r : Triple} (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L)
    (hqr : q ≠ r) (hpq : Adjacent p q) (hpr : Adjacent p r)
    {v : Nat} (hvp : Hits v p) (hvq : Hits v q) :
    r ∈ avoid v L ∧ Leaf (avoid v L) r := by
  have hnr : ¬ Hits v r := by
    intro hh
    rcases (shared_label_exact hA hx L hv hp hq hpq.1 hvp hvq hr).mp hh with he | he
    · exact hpr.1 he.symm
    · exact hqr he.symm
  refine ⟨(mem_avoid v L r).mpr ⟨hr,hnr⟩,?_⟩
  obtain ⟨s,hs,t,ht,hst,hrs,hrt,hall⟩ :=
    nonleaf_two_neighbors hA hx L hv hn hcore r hr
  have hrp : Adjacent r p := by
    obtain ⟨hne,u,hu,hru⟩ := hpr
    exact ⟨hne.symm,u,hru,hu⟩
  intro a ha b hb hra hrb
  obtain ⟨haL,hano⟩ := (mem_avoid v L a).mp ha
  obtain ⟨hbL,hbno⟩ := (mem_avoid v L b).mp hb
  have hanp : a ≠ p := fun he => hano (he.symm ▸ hvp)
  have hbnp : b ≠ p := fun he => hbno (he.symm ▸ hvp)
  rcases hall p hp hrp with hps | hpt
  · have hat : a = t := (hall a haL hra).resolve_left (fun he => hanp (he.trans hps.symm))
    have hbt : b = t := (hall b hbL hrb).resolve_left (fun he => hbnp (he.trans hps.symm))
    exact hat.trans hbt.symm
  · have has' : a = s := (hall a haL hra).resolve_right (fun he => hanp (he.trans hpt.symm))
    have hbs : b = s := (hall b hbL hrb).resolve_right (fun he => hbnp (he.trans hpt.symm))
    exact has'.trans hbs.symm

/-- A finite decision tree with exact local repair transitions.
The number labels record the optimum, not a chosen arbitrary cover. -/
inductive RepairTree : List Triple → Nat → Prop
  | empty : RepairTree [] 0
  | leaf {L : List Triple} {p : Triple} {v n : Nat} :
      p ∈ L → Hits v p →
      (∀ q ∈ L, Adjacent p q → Hits v q) →
      RepairTree (avoid v L) n → RepairTree L (n+1)
  | fork {L : List Triple} {p : Triple} {v w n m : Nat} :
      SplitChoice L p v w → RepairTree (avoid v L) n →
      RepairTree (avoid w L) m → RepairTree L (min n m+1)

theorem budget_zero_iff (L : List Triple) : Budget L 0 ↔ L = [] := by
  constructor
  · rintro ⟨D,hD,hc⟩
    have hnil : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst D
    cases L with
    | nil => rfl
    | cons p L =>
      obtain ⟨v,hv,_⟩ := hc p List.mem_cons_self
      simp at hv
  · rintro rfl
    exact ⟨[],by simp,by simp [Covers]⟩

/-- Soundness for every budget, including zero. -/
theorem repair_tree_exact {L : List Triple} {n : Nat} (h : RepairTree L n) :
    ∀ k, Budget L k ↔ n ≤ k := by
  induction h with
  | empty =>
    intro k
    constructor
    · intro _
      exact Nat.zero_le _
    · intro _
      exact ⟨[],by simp,by simp [Covers]⟩
  | @leaf L p v n hp hh hmax tr ih =>
    intro k
    cases k with
    | zero =>
      rw [budget_zero_iff]
      constructor
      · intro he
        rw [he] at hp
        simp at hp
      · intro he
        omega
    | succ k =>
      rw [leaf_step_budget_iff hp hh hmax k,ih k]
      omega
  | @fork L p v w n m hc trv trw ihv ihw =>
    intro k
    cases k with
    | zero =>
      rw [budget_zero_iff]
      constructor
      · intro he
        have hp := hc.1
        rw [he] at hp
        simp at hp
      · intro he
        omega
    | succ k =>
      rw [split_budget_iff hc k,ihv k,ihw k]
      omega

/-- Completeness: every valid duplicate-free residual has a finite exact
repair tree. Its leaf or two-way split is justified by the actual
Sidon ownership geometry, and both recursive states strictly shrink. -/
theorem exists_repair_tree {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (L : List Triple) (hn : L.Nodup) (hv : ∀ p ∈ L, Valid A x p) :
    ∃ n, RepairTree L n := by
  classical
  suffices ∀ k (R : List Triple), R.length = k → R.Nodup →
      (∀ p ∈ R, Valid A x p) → ∃ n, RepairTree R n from this _ L rfl hn hv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hlen hnd hval
    by_cases he : R = []
    · subst R
      exact ⟨0,.empty⟩
    · have recurse (p : Triple) (hp : p ∈ R) (v : Nat) (hh : Hits v p) :
          ∃ n, RepairTree (avoid v R) n := by
        have hlt := avoid_length_lt hp hh
        exact ih _ (by omega) _ rfl (List.Pairwise.filter _ hnd)
          (fun q hq => hval q ((mem_avoid v R q).mp hq).1)
      by_cases hleaf : ∃ p ∈ R, Leaf R p
      · obtain ⟨p,hp,hl⟩ := hleaf
        obtain ⟨v,hh,hmax⟩ := leaf_label hl
        obtain ⟨n,tr⟩ := recurse p hp v hh
        exact ⟨n+1,.leaf hp hh hmax tr⟩
      · have hp' : ∃ p, p ∈ R := by
          cases R with
          | nil => exact (he rfl).elim
          | cons p R => exact ⟨p,List.mem_cons_self⟩
        obtain ⟨p,hp⟩ := hp'
        obtain ⟨q,hq,r,hr,hqr,hpq,hpr,hall⟩ :=
          nonleaf_two_neighbors hA hx R hval hnd hleaf p hp
        obtain ⟨v,w,_,_,hc⟩ := two_neighbor_choice hA hx R hval hp hq hr hqr hpq hpr hall
        obtain ⟨n,trv⟩ := recurse p hp v hc.2.1
        obtain ⟨m,trw⟩ := recurse p hp w hc.2.2.1
        exact ⟨min n m+1,.fork hc trv trw⟩

/-- No-midpoint full insertion has an exact repair-tree optimum. -/
theorem full_no_midpoint_tree {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (hmid : ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c) :
    ∃ n, RepairTree (collisions A x) n ∧
      ∀ k, (∃ D : List Nat, D.length ≤ k ∧ IsSidon (x :: remaining A D)) ↔ n ≤ k := by
  obtain ⟨n,tr⟩ := exists_repair_tree hA hx (collisions A x) (collisions_nodup A x)
    (fun p hp => (mem_collisions A x p).mp hp)
  refine ⟨n,tr,?_⟩
  intro k
  rw [← repair_tree_exact tr k]
  constructor
  · rintro ⟨D,hD,hR⟩
    exact ⟨D,hD,((insertion_iff_covers hA hx).mp hR).1⟩
  · rintro ⟨D,hD,hC⟩
    exact ⟨D,hD,(insertion_iff_covers hA hx).mpr
      ⟨hC,fun b hb c hc he => (hmid b hb c hc he).elim⟩⟩

/-- With a midpoint, solve two residual repair trees and take the
smaller cost plus one. Every budget is characterized exactly. -/
theorem full_midpoint_tree {A : List Nat} {x b c : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hb : b ∈ A) (hc : c ∈ A)
    (he : x+x = b+c) :
    ∃ n m, RepairTree (avoid b (collisions A x)) n ∧
      RepairTree (avoid c (collisions A x)) m ∧
      ∀ k, (∃ D : List Nat, D.length ≤ k ∧ IsSidon (x :: remaining A D)) ↔ min n m+1 ≤ k := by
  have hn (v : Nat) : (avoid v (collisions A x)).Nodup :=
    List.Pairwise.filter _ (collisions_nodup A x)
  have hv (v : Nat) (p : Triple) (hp : p ∈ avoid v (collisions A x)) : Valid A x p :=
    (mem_collisions A x p).mp ((mem_avoid v _ p).mp hp).1
  obtain ⟨n,trb⟩ := exists_repair_tree hA hx _ (hn b) (hv b)
  obtain ⟨m,trc⟩ := exists_repair_tree hA hx _ (hn c) (hv c)
  refine ⟨n,m,trb,trc,?_⟩
  intro k
  cases k with
  | zero =>
    constructor
    · rintro ⟨D,hD,hR⟩
      have hnil : D = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hh := ((insertion_iff_covers hA hx).mp hR).2 b hb c hc he
      rw [hnil] at hh
      simp at hh
    · intro hh
      omega
  | succ k =>
    rw [midpoint_budget_iff hA hx hb hc he (k+1)]
    constructor
    · rintro ⟨v,hv',j,hj,hjlen⟩
      have hbudget : Budget (avoid v (collisions A x)) k :=
        (cover_budget_iff hA hx _ (hn v) (hv v) k).mpr ⟨j,hj,by omega⟩
      rcases hv' with h | h
      · subst v
        have hh := (repair_tree_exact trb k).mp hbudget
        omega
      · subst v
        have hh := (repair_tree_exact trc k).mp hbudget
        omega
    · intro hk
      have hnm : n ≤ k ∨ m ≤ k := by omega
      rcases hnm with hh | hh
      · have hbudget := (repair_tree_exact trb k).mpr hh
        obtain ⟨j,hj,hjlen⟩ := (cover_budget_iff hA hx _ (hn b) (hv b) k).mp hbudget
        exact ⟨b,Or.inl rfl,j,hj,by omega⟩
      · have hbudget := (repair_tree_exact trc k).mpr hh
        obtain ⟨j,hj,hjlen⟩ := (cover_budget_iff hA hx _ (hn c) (hv c) k).mp hbudget
        exact ⟨c,Or.inr rfl,j,hj,by omega⟩

/-- Unrestricted candidate: there is a certified finite optimum and
a feasible deletion list of exactly that size (list repetitions allowed).
The preceding two constructions identify the optimum using repair trees. -/
theorem full_insertion_optimum {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) :
    ∃ n, ∃ D : List Nat, D.length = n ∧ IsSidon (x :: remaining A D) ∧
      ∀ E : List Nat, IsSidon (x :: remaining A E) → n ≤ E.length := by
  classical
  have hex : ∃ n, ∀ k,
      (∃ D : List Nat, D.length ≤ k ∧ IsSidon (x :: remaining A D)) ↔ n ≤ k := by
    by_cases h : ∃ b ∈ A, ∃ c ∈ A, x+x = b+c
    · obtain ⟨b,hb,c,hc,he⟩ := h
      obtain ⟨n,m,_,_,hcost⟩ := full_midpoint_tree hA hx hb hc he
      exact ⟨min n m+1,hcost⟩
    · have hn : ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c :=
        fun b hb c hc he => h ⟨b,hb,c,hc,he⟩
      obtain ⟨n,_,hcost⟩ := full_no_midpoint_tree hA hx hn
      exact ⟨n,hcost⟩
  obtain ⟨n,hcost⟩ := hex
  obtain ⟨D,hle,hD⟩ := (hcost n).mpr (Nat.le_refl n)
  have hge := (hcost D.length).mp ⟨D,Nat.le_refl _,hD⟩
  exact ⟨n,D,by omega,hD,fun E hE => (hcost E.length).mp ⟨E,Nat.le_refl _,hE⟩⟩

#print axioms nonleaf_two_neighbors
#print axioms shared_label_exact
#print axioms two_neighbor_choice
#print axioms split_budget_iff
#print axioms opening_exposes_leaf
#print axioms repair_tree_exact
#print axioms exists_repair_tree
#print axioms full_no_midpoint_tree
#print axioms full_midpoint_tree
#print axioms full_insertion_optimum

end SidonInsertionRepair
