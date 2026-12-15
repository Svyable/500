import Arc
import Menu

namespace PrimeRota.Rings
open Three Matrix Equiv Finset
local notation "J" => Fin 3
variable {K : Type*} [Field K] {R : Type*} [CommRing R]

/-- After the first two bases the player announces at most n choices.
The adversary sees the menu before choosing C. -/
def Menu (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ A B : Mat R, IsUnit A.det → IsUnit B.det →
    ∃ S : Finset (Perm J), S.card ≤ n ∧ ∀ C : Mat R, IsUnit C.det →
      ∃ b ∈ S, Completes A B C b

lemma Menu.mono {n m : ℕ} (h : Menu R n) (le : n ≤ m) : Menu R m := by
  intro A B ha hb
  obtain ⟨S,small,w⟩ := h A B ha hb
  exact ⟨S,small.trans le,w⟩

lemma Veto.single (h : Veto R) : Menu R 1 := by
  intro A B ha hb
  obtain ⟨b,_,g⟩ := h A B ha hb 0 0
  exact ⟨{b},by simp, fun C hc => ⟨b,by simp,g C hc⟩⟩

lemma OfflineVeto.four (h : OfflineVeto R) : Menu R 4 := by
  intro A B ha hb
  refine ⟨univ.filter (fun b : Perm J => b 0 ≠ 0),by decide,?_⟩
  intro C hc
  obtain ⟨b,ne,g⟩ := h A B C ha hb hc 0 0
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,ne⟩,g⟩

lemma Menu.offline {n : ℕ} (h : Menu R n) : Offline J R := by
  intro B hb
  obtain ⟨_,_,t⟩ := h _ _ (hb 0) (hb 1)
  obtain ⟨b,_,c,g⟩ := t _ (hb 2)
  refine ⟨![1,b,c],fun j => ?_⟩
  rw [← Matrix.det_transpose]
  have e : (column B ![1,b,c] j)ᵀ = rows (B 0) (B 1) (B 2) j (b j) (c j) := by
    ext r s
    fin_cases r <;> rfl
  rw [e]
  exact g j

lemma Menu.cubic (h : Menu K 3) : Cubic K := by
  by_contra hc
  obtain ⟨B,hb,trapB⟩ := three_fail hc
  obtain ⟨S,small,t⟩ := h 1 B (by simp) (isUnit_iff_ne_zero.mpr hb)
  obtain ⟨C,hC,bad⟩ := trapB S small
  obtain ⟨b,p,c,w⟩ := t C (isUnit_iff_ne_zero.mpr hC)
  apply bad b p
  refine ⟨c,fun i => ?_⟩
  rw [← std]
  exact (w i).ne_zero

lemma Menu.map {n : ℕ} (h : Menu R n) (f : R →+* K) (onto : Function.Surjective f)
    (detect : ∀ a, IsUnit a ↔ f a ≠ 0) : Menu K n := by
  have liftM (M : Mat K) := lift_matrix f onto M
  have unit (M : Mat R) := unit_map f detect M
  intro A B
  obtain ⟨A',rfl⟩ := liftM A
  obtain ⟨B',rfl⟩ := liftM B
  intro ha hb
  obtain ⟨S,p,t⟩ := h A' B' ((unit _).mpr ha) ((unit _).mpr hb)
  refine ⟨S,p,?_⟩
  intro C
  obtain ⟨C',rfl⟩ := liftM C
  intro hc
  obtain ⟨b,q,c,w⟩ := t C' ((unit _).mpr hc)
  refine ⟨b,q,c,fun j => ?_⟩
  have e : f.mapMatrix (rows A' B' C' j (b j) (c j)) =
      rows (f.mapMatrix A') (f.mapMatrix B') (f.mapMatrix C') j (b j) (c j) := by
    ext r s
    fin_cases r <;> rfl
  rw [← e]
  exact (unit _).mp (w j)

open IsLocalRing

/-- At rank three the least menu size is one or four over every local ring.
Over a nonlocal nonzero ring even the full menu fails. -/
theorem menu_iff [Nontrivial R] (n : ℕ) :
    Menu R n ↔ IsLocalRing R ∧ 0 < n ∧ (4 ≤ n ∨ Online J R) := by
  constructor
  · intro h
    have loc := h.offline.localRing (x := 0) (y := 1) (by decide)
    obtain ⟨S,p,t⟩ := h 1 1 (by simp) (by simp)
    obtain ⟨b,q,_⟩ := t 1 (by simp)
    refine ⟨loc,(card_pos.mpr ⟨b,q⟩).trans_le p,?_⟩
    by_cases le : 4 ≤ n
    · exact Or.inl le
    have g : Menu R 3 := h.mono (by omega)
    have w := g.map (residue R) residue_surjective
      (fun a => (residue_ne_zero_iff_isUnit a).symm)
    exact Or.inr (rank3_online.mpr ⟨loc,w.cubic⟩)
  · rintro ⟨loc,pos,le|win⟩
    · exact (offline_veto_iff.mpr loc).four.mono le
    · exact (rank3_veto.mpr win).single.mono pos

end PrimeRota.Rings
#print axioms PrimeRota.Rings.menu_iff
