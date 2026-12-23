module
public import Residue709
@[expose] public section
namespace Erdos709
open Finset

def stepSize (p : ℕ × ℕ) := p.1 * p.2

def loadAt (P : Finset (ℕ × ℕ)) (z : ℕ) :=
  (P.filter fun p => stepSize p = z).card

private abbrev Mark := (ℕ × ℕ) × ℕ
private def point (s : ℕ) (m : Mark) :=
  s + (m.1.1 - s % m.1.1) + m.2 * m.1.1

private theorem hit {s k M d i : ℕ} (hd : 0 < d) (le : d ≤ M) (hi : i < k) (t : ℕ) :
    s < point s ((d,t),i) ∧ point s ((d,t),i) ≤ s+k*M ∧ d ∣ point s ((d,t),i) := by
  have rem := Nat.mod_lt s hd
  have b := Nat.mul_le_mul hi le
  rw [Nat.succ_mul] at b
  simp only [point]
  refine ⟨by omega,by omega,⟨s/d+1+i,?_⟩⟩
  · have := Nat.mod_add_div s d
    rw [mul_add,mul_add,mul_one,mul_comm d i]
    omega

private def encode (s : ℕ) (p : Mark × Mark) : ℕ × ℕ × ℕ :=
  let u := point s p.1
  let z := stepSize p.2.1
  (p.1.1.1, u+z, u+2*z)

private def paths (P : Finset (ℕ × ℕ)) (k s : ℕ) :=
  let G := P ×ˢ range k
  (G ×ˢ G).filter fun p => point s p.1 = point s p.2

variable {D : Finset ℕ} {P : Finset (ℕ × ℕ)} {M k s B : ℕ}

private theorem path_bound (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ B) :
    (paths P k s).card ≤ (k*B) * (triples D (neighborhood D s (3*k*M))).card := by
  let U := neighborhood D s (3*k*M)
  have info (p : Mark × Mark) (hp : p ∈ paths P k s) :
      ((p.1.1 ∈ P ∧ p.1.2 < k) ∧ (p.2.1 ∈ P ∧ p.2.2 < k)) ∧
      point s p.1 = point s p.2 := by
    simpa only [paths,mem_filter,mem_product,mem_range] using hp
  have bounds (m : Mark) (hm : m.1 ∈ P ∧ m.2 < k) :
      m.1.1 ∈ D ∧ s < point s m ∧ point s m ≤ s+k*M ∧ m.1.1 ∣ point s m := by
    have a := (mem_product.mp (sub hm.1)).1
    exact ⟨a, hit (hd _ a).1 (hd _ a).2 hm.2 m.1.2⟩
  have maps : ∀ p ∈ paths P k s, encode s p ∈ triples D U := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,eq⟩ := info p hp
    obtain ⟨da,_,_,div⟩ := bounds p.1 ha
    obtain ⟨db,lo,hi,div'⟩ := bounds p.2 hb
    have t := (mem_Icc.mp (mem_product.mp (sub hb.1)).2).2
    have lim : stepSize p.2.1 ≤ k*M := by
      unfold stepSize
      rw [mul_comm]
      exact Nat.mul_le_mul t (hd _ db).2
    have z : p.2.1.1 ∣ stepSize p.2.1 := dvd_mul_right _ _
    have mul : 3*k*M = 3*(k*M) := by ring
    have add (r : ℕ) (hr : r ≤ 2) : point s p.1 + r * stepSize p.2.1 ∈ U := by
      rw [eq]
      have := Nat.mul_le_mul hr lim
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        _,db,dvd_add div' (dvd_mul_of_dvd_right z r)⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨da,mem_product.mpr
      ⟨by simpa [encode] using add 1 (by decide),add 2 le_rfl⟩⟩,?_⟩
    simp only [encode]
    rw [show 2*(point s p.1 + stepSize p.2.1) =
      point s p.1 + (point s p.1 + 2*stepSize p.2.1) by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr div).add_right _ |>.trans (by rw [zero_add])
  apply card_le_mul_card_image_of_maps_to maps
  rintro ⟨d,x,w⟩ _
  let F := (paths P k s).filter fun p => encode s p = (d,x,w)
  have facts (p : Mark × Mark) (hp : p ∈ F) :
      p.1.1.1 = d ∧ p.1.1.2 ∈ Icc 1 k ∧ p.2.1 ∈ P ∧ stepSize p.2.1 = w-x ∧
      point s p.1 = 2*x-w ∧ point s p.2 = 2*x-w := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨⟨ha,hb⟩,eq⟩ := info p h
    simp only [encode,Prod.mk.injEq] at e
    exact ⟨e.1,(mem_product.mp (sub ha.1)).2,hb.1,by omega,by omega,by omega⟩
  have unique (m n : Mark) (hm : m.1 ∈ P) (e : m.1 = n.1)
      (u : point s m = point s n) : m = n := by
    have pos := (hd _ (mem_product.mp (sub hm)).1).1
    unfold point at u
    rw [← e] at u
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel u))
  let Q := P.filter fun p => stepSize p = w-x
  refine (card_le_card_of_injOn (s := F) (t := Icc 1 k ×ˢ Q)
    (fun p => (p.1.1.2,p.2.1)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨_,t,h,z,_⟩ := facts p hp
    exact mem_product.mpr ⟨t,mem_filter.mpr ⟨h,z⟩⟩
  · intro p hp q hq eq
    obtain ⟨a,_,b,_,u,v⟩ := facts p hp
    obtain ⟨a',_,_,_,u',v'⟩ := facts q hq
    exact Prod.ext (unique p.1 q.1 (info p (mem_filter.mp hp).1).1.1.1
      (Prod.ext (a.trans a'.symm) (congrArg Prod.fst eq)) (u.trans u'.symm))
      (unique p.2 q.2 b (congrArg Prod.snd eq) (v.trans v'.symm))
  · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (cap _)

/-- Keep any collection of short shifts. Only the retained multiplicities
enter the estimate. The energy counts differences actually seen in the union. -/
theorem shift_energy (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ B) (s : ℕ) :
    let U := neighborhood D s (3*k*M)
    P.card^2 * k ≤ U.card * B * energy D U := by
  intro U
  let G := P ×ˢ range k
  have h := Vertical.card_sq_le_image_mul_fiberPairs G (point s)
  have hu : (G.image (point s)).card ≤ U.card := by
    apply card_le_card
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨a,i⟩ := mem_product.mp hm
    have d := (mem_product.mp (sub a)).1
    obtain ⟨lo,hi,dv⟩ := hit (s := s) (hd _ d).1 (hd _ d).2 (mem_range.mp i) m.1.2
    have le : k*M ≤ 3*k*M := Nat.mul_le_mul_right _ (by omega)
    change s < point s m at lo
    change point s m ≤ s+k*M at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans (Nat.add_le_add_left le s)⟩,_,d,dv⟩
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = G.card^2 := by simp only [G,card_product,card_range]; ring
    _ ≤ U.card * (paths P k s).card := h.trans (Nat.mul_le_mul_right _ hu)
    _ ≤ U.card * (k*B * energy D U) := Nat.mul_le_mul_left _
      ((path_bound hd sub cap).trans (Nat.mul_le_mul_left _ (triples_le _ _)))
    _ = _ := by ring

theorem expansion {H : ℕ} (hB : 0 < B) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ B) (s : ℕ)
    (off : ∀ x ∈ neighborhood D s (3*k*M), ∀ y ∈ neighborhood D s (3*k*M), x ≠ y →
      (D.filter fun d => 2*x ≡ 2*y [MOD d]).card ≤ H)
    (large : D.card^2 * (B * (D.card + D.card*H)) ≤ P.card^2 * k) :
    D.card ≤ (neighborhood D s (3*k*M)).card := by
  let U := neighborhood D s (3*k*M)
  by_contra! bad
  change U.card < D.card at bad
  have positive : 0 < B * (D.card + D.card*H) := Nat.mul_pos (by omega) (by omega)
  have le : D.card^2 * (B * (D.card + D.card*H)) ≤ U.card^2 * (B * (D.card + D.card*H)) := by
    calc
      _ ≤ U.card * B * energy D U := large.trans (shift_energy hd hk sub cap s)
      _ ≤ U.card * B * (U.card * (D.card + D.card*H)) := Nat.mul_le_mul_left _
        ((energy_le off).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ bad.le) _)))
      _ = _ := by ring
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_right le positive)) (Nat.pow_lt_pow_left bad (by decide))
end Erdos709
