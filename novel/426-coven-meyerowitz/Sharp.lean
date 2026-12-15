import Atlas404

open scoped BigOperators
open Polynomial
noncomputable section
namespace Atlas426.Window

/-- Counting the same triples in two orders recovers the mass of G. -/
theorem mass_identity (F G : Finset ℤ) (B : Set ℤ) (hB : UniqueCover F B) (t : ℤ) :
    (∑ a ∈ F, ∑ b ∈ G, bit B (t-a-b)) = (G.card : ℚ) := by
  rw [Finset.sum_comm]
  have eq : ∀ b : ℤ, (∑ a ∈ F, bit B (t-a-b)) = 1 := by
    intro b
    simp_rw [sub_right_comm t _ b]
    exact exact_bit F B (t-b) (hB _)
  simp [eq]

/-- A target multiplicity profile of constant value r is forced by D samples
and one scalar mass equation. No bound on G or period assumption. -/
theorem multiplicity_iff (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ)
    (hB : UniqueCover F B) (G : Finset ℤ) (s : ℤ) (r : ℚ) :
    (∀ i : ℤ, (∑ b ∈ G, bit B (i-b)) = r) ↔
      (G.card : ℚ) = F.card * r ∧
      ∀ i : ℤ, s ≤ i → i < s + diam F h → (∑ b ∈ G, bit B (i-b)) = r := by
  constructor
  · intro hg
    refine ⟨?_, fun i _ _ => hg i⟩
    rw [← mass_identity F G B hB 0]
    simp [hg]
  rintro ⟨mass,seed⟩
  refine propagate h s (fun i => (∑ b ∈ G, bit B (i-b)) = r) seed ?_
  intro t a ha ih
  have eq := (mass_identity F G B hB t).trans mass
  have const : (∑ _a ∈ F, r) = (F.card : ℚ) * r := by simp
  rw [← const, ← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add F (fun _ => r) ha,
    Finset.sum_congr (s₁ := F.erase a) rfl ih] at eq
  exact add_left_cancel eq

theorem common_iff (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ)
    (hB : UniqueCover F B) (G : Finset ℤ) (s : ℤ) :
    UniqueCover G B ↔ G.card = F.card ∧ Patch G B s (diam F h) := by
  have eq := multiplicity_iff F h B hB G s 1
  simp only [mul_one, Nat.cast_inj] at eq
  constructor
  · intro hg
    exact ⟨(eq.mp (fun i => exact_bit G B i (hg i))).1, fun t _ _ => hg t⟩
  rintro ⟨mass,patch⟩
  have he := eq.mpr ⟨mass, fun i l u => exact_bit G B i (patch i l u)⟩
  have hb : ∀ i, bit B i = 0 ∨ bit B i = 1 := by intro i; unfold bit; split <;> simp
  have hg := boolean_cover G (bit B) he hb
  rwa [show {i | bit B i = 1} = B by ext; exact bit_eq B _] at hg

/-- Literal indexed form of ProofAtlas 404. Prime labels may appear in any
order. Unrestricted T2 necessity is due to Jitendra Prajapati. -/
theorem atlas404_indexed (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ)
    (tile : ∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ B ∧ u.1 + u.2 = t)
    {m : ℕ} (hm : 0 < m) (p k : Fin m → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hk : ∀ i, 0 < k i)
    (div : ∀ i, cyclotomic (p i ^ k i) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' h).toNat) :
    cyclotomic (∏ i, p i ^ k i) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' h).toNat := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let e := fun q => k (Function.invFun p q)
  have ep (i : Fin m) : e (p i) = k i := congrArg k (Function.leftInverse_invFun inj i)
  have prod : (∏ q ∈ Finset.univ.image p, q ^ e q) = ∏ i, p i ^ k i := by
    rw [Finset.prod_image inj.injOn]
    simp_rw [ep]
  rw [← prod]
  apply atlas404 F h B tile _ e (Finset.univ_nonempty.image p)
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  · intro q _
    exact hk _
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    rw [ep]
    exact div i

/-- At each positive diameter, even a known correct mass cannot save
one more sample. Move residue 0 to a second copy of residue d. -/
theorem common_sharp (d : ℕ) (hdpos : 0 < d) :
    ∃ (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ) (G : Finset ℤ),
      diam F h = d ∧ UniqueCover F B ∧ G.card = F.card ∧
      Patch G B 1 (d-1) ∧ ¬ UniqueCover G B := by
  let F := (Finset.range (d+1)).image (fun i : ℕ => (i : ℤ))
  let p : ℤ := d + 1
  let B : Set ℤ := {z | p ∣ z}
  have hp : 0 < p := by unfold p; omega
  have mem : ∀ a : ℤ, a ∈ F ↔ 0 ≤ a ∧ a < p := by
    intro a
    unfold F p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [Finset.mem_range] at hi
      omega
    · rintro ⟨hl,hu⟩
      exact ⟨a.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have h0 : (0:ℤ) ∈ F := (mem 0).mpr ⟨le_rfl,hp⟩
  have hd : (d:ℤ) ∈ F := (mem d).mpr (by unfold p; omega)
  have h : F.Nonempty := ⟨0,h0⟩
  have lo : F.min' h = 0 :=
    le_antisymm (Finset.min'_le _ _ h0) ((mem _).mp (Finset.min'_mem _ h)).1
  have hi : F.max' h = d := by
    have := ((mem _).mp (Finset.max'_mem _ h)).2
    have := Finset.le_max' _ _ hd
    unfold p at *
    omega
  have hb : (0:ℤ) ∈ B := dvd_zero _
  have rem : ∀ a b : ℤ, a ∈ F → b ∈ B → (a+b) % p = a := by
    intro a b ha hB
    obtain ⟨l,u⟩ := (mem a).mp ha
    obtain ⟨m,hm⟩ := (show p ∣ b from hB)
    rw [hm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt l u]
  have hn : (-1:ℤ) ∉ F := fun ha => by have := (mem _).mp ha; omega
  let G := insert (-1:ℤ) (F.erase 0)
  refine ⟨F,h,B,G,?_,?_,?_,?_,?_⟩
  · simp [diam,hi,lo]
  · intro t
    have hdiv : t % p + p * (t/p) = t := by rw [Int.emod_def, sub_add_cancel]
    refine ⟨(t % p,p*(t/p)),⟨(mem _).mpr ⟨Int.emod_nonneg t hp.ne', Int.emod_lt_of_pos t hp⟩,
      ⟨t/p,rfl⟩,hdiv⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb',hab⟩
    change a + b = t at hab
    have he := rem a b ha hb'
    rw [hab] at he
    exact Prod.ext he.symm (show b = p * (t / p) by omega)
  · have hx : (-1:ℤ) ∉ F.erase 0 := fun ha => hn (Finset.mem_erase.mp ha).2
    unfold G
    rw [Finset.card_insert_of_notMem hx, Finset.card_erase_add_one h0]
  · intro t ht hu
    have htp : t < d := by omega
    refine ⟨(t,0),⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨by omega,(mem t).mpr ⟨by omega,by unfold p; omega⟩⟩), hb,add_zero _⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb',hab⟩
    change a + b = t at hab
    rcases Finset.mem_insert.mp ha with he | he
    · change p ∣ b at hb'
      have hbpos : 0 < b := by omega
      have := Int.le_of_dvd hbpos hb'
      unfold p at *
      omega
    have heq := rem a b (Finset.mem_erase.mp he).2 hb'
    rw [hab,Int.emod_eq_of_lt (by omega) (by unfold p; omega)] at heq
    exact Prod.ext heq.symm (show b = 0 by omega)
  · intro hall
    obtain ⟨⟨a,b⟩,⟨ha,hb',hab⟩,_⟩ := hall 0
    change a + b = 0 at hab
    rcases Finset.mem_insert.mp ha with he | he
    · change p ∣ b at hb'
      have := Int.le_of_dvd (show 0 < b by omega) hb'
      unfold p at *
      omega
    have heq := rem a b (Finset.mem_erase.mp he).2 hb'
    rw [hab, Int.zero_emod] at heq
    exact (Finset.mem_erase.mp he).1 heq.symm

end Atlas426.Window
end
#print axioms Atlas426.Window.mass_identity
#print axioms Atlas426.Window.multiplicity_iff
#print axioms Atlas426.Window.common_iff
#print axioms Atlas426.Window.common_sharp
#print axioms Atlas426.Window.atlas404_indexed
