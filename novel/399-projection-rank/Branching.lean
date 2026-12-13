import Fixed
namespace ProofAtlas500.Trifference.Network
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (Word n)} {F : Family n} {S : Block n}

abbrev State (n : ℕ) := Word n × Word n × Word n
def live (F : Family n) (T : Block n) (p : State n) :=
  Realizes F p.1 p.2.1 p.2.2 ∧ rain p.1 p.2.1 p.2.2 = T
noncomputable def reach (C : Finset (Word n)) (F : Family n) (p : State n) :=
  pool C F p.1 p.2.1 p.2.2

inductive Move (C : Finset (Word n)) (F : Family n) : State n → State n → Prop
| turn (a b c) : Move C F (a,b,c) (b,c,a)
| change (a b c w) (hw : w ∈ choices C F a b c) : Move C F (a,b,c) (a,b,w)

theorem walk {T : Block n} {p q : State n}
    (fixed : ∀ a b c, Realizes F a b c → ∀ w ∈ choices C F a b c,
      pool C F a b w = pool C F a b c)
    (start : live F T p) (path : Relation.ReflTransGen (Move C F) p q) :
    live F T q ∧ reach C F q = reach C F p := by
  induction path with
  | refl => exact ⟨start,rfl⟩
  | tail _ step ih =>
    obtain ⟨⟨hr,he⟩,hp⟩ := ih
    cases step with
    | turn a b c =>
      refine ⟨⟨rotate hr,Eq.trans ?_ he⟩,Eq.trans rotate_pool.symm hp⟩
      change rain b c a = rain a b c
      ext i
      simp only [rain,mem_filter]
      grind
    | change a b c w hw =>
      obtain ⟨_,h,e⟩ := mem_filter.mp hw
      exact ⟨⟨h,e.trans he⟩,(fixed a b c hr w hw).trans hp⟩

/-- At any participating word a single fixed label already reaches
exponentially many partners, before taking any transitive closure. -/
theorem fixed_star (hs : S.card = n/100) (hc : Closed C S F) {D} (hd : D ∈ F) {x} (hx : x ∈ D) :
    ∃ T ⊆ S, 2^(n/8-S.card) <
      ((partners C F x).filter fun y => T ∈ labels C F x y).card := by
  let Y := partners C F x
  let star := fun T => Y.filter fun y => T ∈ labels C F x y
  have sub : Y ⊆ S.powerset.biUnion star := by
    intro y hy
    obtain ⟨_,ne,B,hb,ha,hb'⟩ := mem_filter.mp hy
    have val := hc.2.1 B hb
    obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
      ((card_le_two (a := x) (b := y)).trans_lt (show 2 < B.card by rw [val.2.1]; decide))
    simp only [mem_insert,mem_singleton,not_or] at out
    have g := (val.2.2 x ha y hb' z hz ne (Ne.symm out.1) (Ne.symm out.2)).1
    have h : Realizes F x y z := ⟨ne,Ne.symm out.1,Ne.symm out.2,B,hb,ha,hb',hz⟩
    exact mem_biUnion.mpr ⟨_,mem_powerset.mpr g,mem_filter.mpr ⟨hy,
      mem_image.mpr ⟨z,mem_filter.mpr ⟨val.1 hz,h⟩,rfl⟩⟩⟩
  by_contra! no
  have h := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _
    (2^(n/8-S.card)) (fun T h => no T (mem_powerset.mp h))))
  rw [smul_eq_mul,card_powerset,← pow_add] at h
  rw [Nat.add_sub_of_le (by omega : S.card ≤ n/8)] at h
  exact (hc.2.2.1 D hd x hx).not_ge h

/-- If every fixed-label walk stays in its starting pool, covering one
star may require exponentially many different starting states. -/
theorem many_starts (hs : S.card = n/100) (hc : Closed C S F)
    {D} (hd : D ∈ F) {x} (hx : x ∈ D)
    (fixed : ∀ a b c, Realizes F a b c → ∀ w ∈ choices C F a b c,
      pool C F a b w = pool C F a b c) :
    ∃ T ⊆ S, ∀ (P : Finset (State n)) (K : ℕ),
      (∀ p ∈ P, live F T p ∧ (reach C F p).card ≤ K) →
      (∀ y ∈ partners C F x, T ∈ labels C F x y →
        ∃ p ∈ P, ∃ z, Relation.ReflTransGen (Move C F) p (x,y,z)) →
      2^(n/8-S.card) < P.card*K := by
  obtain ⟨T,hT,h⟩ := fixed_star hs hc hd hx
  refine ⟨T,hT,?_⟩
  intro P K valid cover
  have sub : ((partners C F x).filter fun y => T ∈ labels C F x y) ⊆
      P.biUnion (reach C F) := by
    intro y hy
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    obtain ⟨p,hp,z,path⟩ := cover y hy ht
    obtain ⟨⟨hr,_⟩,he⟩ := walk fixed (valid p hp).1 path
    refine mem_biUnion.mpr ⟨p,hp,?_⟩
    rw [← he]
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hy).1,rotate (rotate hr),rfl⟩)
  apply h.trans_le
  apply (card_le_card sub).trans
  rw [← smul_eq_mul]
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun p hp => (valid p hp).2)

#print axioms many_starts
#print axioms walk
#print axioms fixed_star
end ProofAtlas500.Trifference.Network
