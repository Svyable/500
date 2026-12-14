import GapResilience

namespace GapResilience
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def base : Finset ℕ := {0,2,6,8,12,86,90,92,96,98,102}
private def Build (K k a b : ℕ) : Prop :=
  ∃ U : Finset ℕ, U.card = k ∧ (starts U 2).card = a ∧ (starts U 4).card = b ∧
    ∀ x ∈ U, ∃ t ∈ base, ∀ p : ℕ, p.Prime → p ≤ K → x % p = t % p

private theorem tile {K k a b : ℕ} (U : Finset ℕ) (sub : U ⊆ base)
    (e : U.card = k) (f : (starts U 2).card = a) (g : (starts U 4).card = b) :
    Build K k a b :=
  ⟨U,e,f,g,fun x hx => ⟨x,sub hx,fun _ _ _ => rfl⟩⟩

private theorem join {K k a b l c d : ℕ} (u : Build K k a b) (v : Build K l c d) :
    Build K (k+l) (a+c) (b+d) := by
  obtain ⟨U,uk,ua,ub,uh⟩ := u
  obtain ⟨V,vl,vc,vd,vh⟩ := v
  let M := (U.sup id+5)*K.factorial
  have small (x) (hx : x ∈ U) : x+4 < M := by
    have h : x ≤ U.sup id := le_sup (f := id) hx
    have := Nat.mul_le_mul_left (U.sup id+5) (Nat.factorial_pos K)
    unfold M
    omega
  let shift := fun y : ℕ => M+y
  have count (X Y : Finset ℕ) (sub : X ⊆ U) :
      (X ∪ Y.image shift).card = X.card + Y.card := by
    have dis : Disjoint X (Y.image shift) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      have := small _ (sub hx)
      unfold shift at this
      omega
    rw [card_union_of_disjoint dis,card_image_of_injective _ (show Function.Injective shift from
      fun _ _ => Nat.add_left_cancel)]
  let W := U ∪ V.image shift
  have adj (g : ℕ) (hg : g ≤ 4) : starts W g = starts U g ∪ (starts V g).image shift := by
    ext x
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      rcases mem_union.mp h1 with hu|hv
      · refine mem_union_left _ (mem_filter.mpr ⟨hu,?_⟩)
        rcases mem_union.mp h2 with h|h
        · exact h
        obtain ⟨y,_,e⟩ := mem_image.mp h
        have := small _ hu
        unfold shift at e
        omega
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      refine mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,rfl⟩)
      rcases mem_union.mp h2 with h|h
      · have := small _ h
        unfold shift at this
        omega
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      unfold shift at e
      exact (show z = y+g by omega) ▸ hz
    intro h
    rcases mem_union.mp h with hu|hv
    · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hu).1,mem_union_left _ (mem_filter.mp hu).2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ h1),
      mem_union_right _ (mem_image.mpr ⟨y+g,h2,(Nat.add_assoc _ _ _).symm⟩)⟩
  refine ⟨W,by unfold W;rw [count _ _ (Subset.refl _),uk,vl],?_,?_,?_⟩
  · rw [adj 2 (by decide),count (starts U 2) (starts V 2) (filter_subset _ _),ua,vc]
  · rw [adj 4 (by decide),count (starts U 4) (starts V 4) (filter_subset _ _),ub,vd]
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact uh x h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨t,ht,e⟩ := vh y hy
  refine ⟨t,ht,fun p hp le => ?_⟩
  have dv : p ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) _
  unfold shift
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod,e p hp le]

private theorem build (K k a b : ℕ) (u : 2*a ≤ k) (v : 2*b ≤ k) (w : 3*a+2*b ≤ 2*k) :
    Build K k a b := by
  induction k using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    by_cases z : k = 0
    · rw [show a = 0 by omega,show b = 0 by omega,z]
      exact tile ∅ (by decide) rfl rfl rfl
    by_cases c0 : 2 ≤ a ∧ 2 ≤ b ∧ 5 ≤ k ∧ 2*a < k ∧ 2*b < k
    · have h := join (ih (k-5) (by omega) (a-2) (b-2) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=5) (a:=2) (b:=2) {0,2,6,8,12} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-5+5=k by omega,show a-2+2=a by omega,show b-2+2=b by omega] at h
    by_cases c1 : 2 ≤ a ∧ 1 ≤ b ∧ a ≥ 2*b
    · have h := join (ih (k-4) (by omega) (a-2) (b-1) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=4) (a:=2) (b:=1) {0,2,6,8} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-4+4=k by omega,show a-2+2=a by omega,show b-1+1=b by omega] at h
    by_cases both : 2 ≤ a ∧ 3 ≤ b ∧ 2*b = k
    · have h := join (ih (k-6) (by omega) (a-2) (b-3) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=6) (a:=2) (b:=3) {86,90,92,96,98,102} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-6+6=k by omega,show a-2+2=a by omega,show b-3+3=b by omega] at h
    by_cases c2 : 1 ≤ a ∧ 2 ≤ b ∧ b > a
    · have h := join (ih (k-4) (by omega) (a-1) (b-2) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=4) (a:=1) (b:=2) {2,6,8,12} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-4+4=k by omega,show a-1+1=a by omega,show b-2+2=b by omega] at h
    by_cases c3 : 1 ≤ a ∧ 1 ≤ b
    · have h := join (ih (k-3) (by omega) (a-1) (b-1) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=3) (a:=1) (b:=1) {0,2,6} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-3+3=k by omega,show a-1+1=a by omega,show b-1+1=b by omega] at h
    by_cases c4 : 1 ≤ a
    · have h := join (ih (k-2) (by omega) (a-1) (b-0) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=2) (a:=1) (b:=0) {0,2} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-2+2=k by omega,show a-1+1=a by omega,show b-0+0=b by omega] at h
    by_cases c5 : 1 ≤ b
    · have h := join (ih (k-2) (by omega) (a-0) (b-1) (by omega) (by omega) (by omega))
        (tile (K:=K) (k:=2) (a:=0) (b:=1) {2,6} (by decide) (by decide) (by decide) (by decide))
      rwa [show k-2+2=k by omega,show a-0+0=a by omega,show b-1+1=b by omega] at h
    have h := join (ih (k-1) (by omega) a b (by omega) (by omega) (by omega))
      (tile (K:=K) (k:=1) (a:=0) (b:=0) {0} (by decide) (by decide) (by decide) (by decide))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.add_zero,Nat.add_zero] at h
private theorem large_prime {U : Finset ℕ} {p : ℕ} (h : U.card<p) :
    ∃ r<p,∀ x∈U,x%p≠r := by
  have hl : (U.image (·%p)).card<(range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨r,mem_range.mp hr,fun x hx he => hn (mem_image.mpr ⟨x,hx,he⟩)⟩


private theorem good_base : Admissible base := by
  intro p hp
  by_cases le : p ≤ 11
  · have := hp.two_le
    interval_cases p
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    · exact ⟨4,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
    · exact ⟨3,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
    · exact ⟨5,by decide,by decide⟩
  exact large_prime (by rw [show base.card = 11 by decide]; omega)

theorem pair_cap {U : Finset ℕ} (ha : Admissible U) {g : ℕ} (hg : g=2 ∨ g=4) :
    2*(starts U g).card ≤ U.card := by
  let S := starts U g
  have sub : S ∪ S.image (·+g) ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2
  have dis : Disjoint S (S.image (·+g)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,h,rfl⟩ := mem_image.mp hy
    exact no_chain ha hg y ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_filter.mp hx).2⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)] at c
  rw [two_mul]
  exact c

theorem region (k a b : ℕ) :
    (∃ U : Finset ℕ, U.card=k ∧ Admissible U ∧ (starts U 2).card=a ∧ (starts U 4).card=b) ↔
      2*a ≤ k ∧ 2*b ≤ k ∧ 3*a+2*b ≤ 2*k := by
  constructor
  · rintro ⟨U,rfl,h,rfl,rfl⟩
    exact ⟨pair_cap h (.inl rfl),pair_cap h (.inr rfl),weighted_bound U h⟩
  rintro ⟨u,v,w⟩
  obtain ⟨U,uk,ua,ub,pat⟩ := build k k a b u v w
  refine ⟨U,uk,?_,ua,ub⟩
  intro p hp
  by_cases le : p ≤ k
  · obtain ⟨r,hr,miss⟩ := good_base p hp
    refine ⟨r,hr,fun x hx => ?_⟩
    obtain ⟨t,ht,e⟩ := pat x hx
    rw [e p hp le]
    exact miss _ ht
  exact large_prime (by omega)

def Cost (U : Finset ℕ) (g a : ℕ) : Prop :=
  ∀ b : ℕ, (∃ D ⊆ U, D.card ≤ b ∧ Hits U g D) ↔ a ≤ b

theorem deletion_region (k a b : ℕ) :
    (∃ U : Finset ℕ, U.card=k ∧ Admissible U ∧ Cost U 2 a ∧ Cost U 4 b) ↔
      2*a ≤ k ∧ 2*b ≤ k ∧ 3*a+2*b ≤ 2*k := by
  have eq {U : Finset ℕ} (h : Admissible U) {g : ℕ} (hg : g=2 ∨ g=4) (d : ℕ) :
      Cost U g d ↔ (starts U g).card = d := by
    simp only [Cost,deletion_iff U h hg]
    constructor
    · intro he
      exact le_antisymm ((he d).mpr le_rfl) ((he _).mp le_rfl)
    · intro he
      simp [he]
  rw [← region]
  exact exists_congr fun U => and_congr_right fun _ => and_congr_right fun h =>
    and_congr (eq h (.inl rfl) a) (eq h (.inr rfl) b)

end GapResilience
#print axioms GapResilience.region
#print axioms GapResilience.deletion_region
