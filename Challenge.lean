module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
/-! # Erdős 709
The definitions window, HasDistinctMultiples, Works and the final theorem
two_fifths are the comparison target. This file includes a full proof.
It extracts the proof from Svyable/500 #333, omitting unused results. -/
@[expose] public section
namespace Vertical
open Finset
theorem card_sq_le_image_mul_fiberPairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    G.card ^ 2 ≤ (G.image f).card *
      ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
  classical
  set c : β → ℕ := fun v => (G.filter (fun x => f x = v)).card with hc
  have hsum : ∑ v ∈ G.image f, c v = G.card := by
    simpa [hc] using (Finset.card_eq_sum_card_image f G).symm
  have hV : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card
      = ∑ v ∈ G.image f, c v ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s :=
      (G ×ˢ G).filter (fun p => f p.1 = f p.2)) (t := G.image f)
      (f := fun p => f p.1) ?_]
    · apply Finset.sum_congr rfl
      intro v hv
      have hfib : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).filter
            (fun p => f p.1 = v)
          = (G.filter (fun x => f x = v)) ×ˢ (G.filter (fun x => f x = v)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
          exact ⟨⟨hx, hxv⟩, ⟨hy, by rw [← hxy, hxv]⟩⟩
        · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxv, hyv]⟩, hxv⟩
      rw [hfib, Finset.card_product]
      show c v * c v = c v ^ 2
      ring
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp.1.1)
  have hCauchy : (∑ v ∈ G.image f, (c v : ℤ)) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, (c v : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hNat : (∑ v ∈ G.image f, c v) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, c v ^ 2 := by
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
    exact hCauchy
  rw [hsum, ← hV] at hNat
  exact hNat
end Vertical
namespace Erdos709
open Finset
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ,
    Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a
def Works (n k : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (M : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, a ≤ M) → (∀ a ∈ A, 2 ≤ a) →
    ∀ start : ℕ, HasDistinctMultiples A start (k * M)
def neighborhood (S : Finset ℕ) (start length : ℕ) : Finset ℕ :=
  (window start length).filter (fun x => ∃ d ∈ S, d ∣ x)
section
def triples (D U : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (D ×ˢ U ×ˢ U).filter fun p => 2*p.2.1 ≡ p.2.2 [MOD p.1]
def energy (D U : Finset ℕ) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ U, (D.filter fun d => 2*x ≡ 2*y [MOD d]).card
private def pairs (U : Finset ℕ) (f g : ℕ → ℕ) :=
  (U ×ˢ U).filter fun w => f w.1 = g w.2
private theorem decompose (U : Finset ℕ) (f g : ℕ → ℕ) (Z : Finset ℕ)
    (h : ∀ x ∈ U, f x ∈ Z) :
    (pairs U f g).card = ∑ z ∈ Z,
      (U.filter fun x => f x = z).card * (U.filter fun y => g y = z).card := by
  rw [card_eq_sum_card_fiberwise (s := pairs U f g) (t := Z) (f := fun p => f p.1) ?_]
  · apply sum_congr rfl
    intro z _
    rw [← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [pairs,mem_filter,mem_product]
    grind
  · intro p hp
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1
private theorem cross (U : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x y, g x = g y → f x = f y) :
    (pairs U f g).card ≤ (pairs U f f).card := by
  let Z := U.image f ∪ U.image g
  have hf : ∀ x ∈ U, f x ∈ Z := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ U, g x ∈ Z := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  have small : (pairs U g g).card ≤ (pairs U f f).card := by
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h _ _ (mem_filter.mp hp).2⟩
  have cs : 2 * (pairs U f g).card ≤ (pairs U f f).card + (pairs U g g).card := by
    rw [decompose U f g Z hf,decompose U f f Z hf,decompose U g g Z hg,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have am (a b : ℕ) : 2 * (a*b) ≤ a*a + b*b := by
      rcases le_total a b with le | le
      · nlinarith [Nat.mul_le_mul_left (b-a) le, Nat.sub_add_cancel le]
      · nlinarith [Nat.mul_le_mul_left (a-b) le, Nat.sub_add_cancel le]
    exact am _ _
  omega
theorem triples_le (D U : Finset ℕ) : (triples D U).card ≤ energy D U := by
  have eq : (triples D U).card = ∑ d ∈ D,
      (pairs U (fun x => 2*x % d) (fun y => y % d)).card := by
    simp only [triples,card_filter,sum_product,pairs]
    rfl
  rw [eq]
  refine (sum_le_sum (s := D) (fun d _ => cross U (fun x => 2*x % d)
    (fun x => x % d) (fun x y h => Nat.ModEq.mul_left 2 (show x ≡ y [MOD d] from h)))).trans ?_
  unfold energy
  simp only [pairs, card_filter, sum_product]
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  rfl
end
section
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
end
section
variable {A : Finset ℕ} {M k H s : ℕ}
private theorem hall (len : ℕ) (h : ∀ D ⊆ A, D.card ≤ (neighborhood D s len).card) :
    HasDistinctMultiples A s len := by
  classical
  let start := s
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start len).filter (fun x => a.1 ∣ x) with htdef
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
      intro s
      set S : Finset ℕ := s.image Subtype.val with hSdef
      have hScard : S.card = s.card :=
        Finset.card_image_of_injOn (fun x _ y _ hxy => Subtype.ext hxy)
      have hSA : S ⊆ A := by
        intro d hd
        simp only [hSdef, Finset.mem_image] at hd
        obtain ⟨⟨d, hdA⟩, _, rfl⟩ := hd
        exact hdA
      have hbi : s.biUnion t = neighborhood S start len := by
        ext x
        simp only [htdef, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
          hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨d, hdA⟩, hds, hxw, hdx⟩
          exact ⟨hxw, d, ⟨⟨d, hdA⟩, hds, rfl⟩, hdx⟩
        · rintro ⟨hxw, d, ⟨⟨d', hdA⟩, hds, rfl⟩, hdx⟩
          exact ⟨⟨d', hdA⟩, hds, hxw, hdx⟩
      rw [hbi, ← hScard]
      exact h S hSA)
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, ↓reduceDIte] at hxy
    have := hf_inj hxy
    exact congrArg Subtype.val this
  · intro a ha
    have hmem := hf_mem ⟨a, ha⟩
    simp only [htdef, Finset.mem_filter] at hmem
    refine ⟨?_, ?_⟩ <;> simp only [ha, ↓reduceDIte]
    · exact hmem.1
    · exact hmem.2
theorem matching_of_energy (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (estimate : ∀ D ⊆ A, let U := neighborhood D s (3*k*M)
      U.card < D.card → ∃ (P : Finset (ℕ × ℕ)) (B : ℕ),
        P.Nonempty ∧ P ⊆ D ×ˢ Icc 1 k ∧ (∀ z, loadAt P z ≤ B) ∧
        D.card * B * energy D U ≤ P.card^2*k) :
    HasDistinctMultiples A s (3*k*M) := by
  apply hall
  intro D sub
  by_contra! bad
  obtain ⟨P,B,hp,hsub,cap,le⟩ := estimate D sub bad
  let U := neighborhood D s (3*k*M)
  have up : P.card^2*k ≤ U.card * B * energy D U :=
    shift_energy (fun d h => hd d (sub h)) hk hsub cap s
  rw [mul_assoc] at le up
  have pos : 0 < B * energy D U := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos (pow_pos (card_pos.mpr hp) 2) hk).trans_le up)
  exact (Nat.not_le_of_lt bad) (Nat.le_of_mul_le_mul_right (le.trans up) pos)
end
section
variable {A D : Finset ℕ} {M k s : ℕ}
def products (D : Finset ℕ) (k : ℕ) :=
  (D ×ˢ Icc 1 k).image stepSize
private theorem reps (D : Finset ℕ) (k : ℕ) :
    ∃ P ⊆ D ×ˢ Icc 1 k, P.card = (products D k).card ∧ ∀ z, loadAt P z ≤ 1 := by
  classical
  have h (z : ℕ) : ∃ p : ℕ × ℕ, z ∈ products D k →
      p ∈ D ×ˢ Icc 1 k ∧ stepSize p = z := by
    by_cases hz : z ∈ products D k
    · obtain ⟨p,hp,e⟩ := mem_image.mp hz
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨(0,0),fun h => False.elim (hz h)⟩
  choose g hg using h
  refine ⟨(products D k).image g,?_,card_image_of_injOn ?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (hg z hz).1
  · intro x hx y hy e
    exact (hg x hx).2.symm.trans ((congrArg stepSize e).trans (hg y hy).2)
  · intro z
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    exact congrArg g ((hg x hx).2.symm.trans ((b.trans d.symm).trans (hg y hy).2))
theorem product_energy (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (hk : 0 < k) (s : ℕ) :
    let U := neighborhood D s (3*k*M)
    (products D k).card^2 * k ≤ U.card * energy D U := by
  obtain ⟨P,hp,he,hc⟩ := reps D k
  simpa only [he,mul_one] using shift_energy hd hk hp hc s
theorem obstruction (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (fail : ¬ HasDistinctMultiples A s (3*k*M)) :
    ∃ D ⊆ A, let U := neighborhood D s (3*k*M)
      U.card < D.card ∧ (products D k).card^2*k < D.card * energy D U := by
  by_contra bad
  apply fail
  apply matching_of_energy hd hk
  intro D sub U small
  obtain ⟨P,hp,he,hc⟩ := reps D k
  obtain ⟨d,a⟩ := card_pos.mp (show 0 < D.card by omega)
  have pos : 0 < (products D k).card := card_pos.mpr
    ⟨_,mem_image_of_mem stepSize (show (d,1) ∈ D ×ˢ Icc 1 k from mem_product.mpr ⟨a,mem_Icc.mpr ⟨le_rfl,hk⟩⟩)⟩
  refine ⟨P,1,card_pos.mp (he.symm ▸ pos),hp,hc,?_⟩
  rw [mul_one,he]
  exact le_of_not_gt fun e => bad ⟨D,sub,small,e⟩
end
section
def equalProducts (D : Finset ℕ) (K : ℕ) :=
  let P := D ×ˢ Icc 1 K
  (P ×ˢ P).filter fun p => stepSize p.1 = stepSize p.2
def collisions (D : Finset ℕ) (K : ℕ) := (equalProducts D K).card
def offSet (D U : Finset ℕ) :=
  (U ×ˢ U ×ˢ D).filter fun p => p.1 ≠ p.2.1 ∧ 2*p.1 ≡ 2*p.2.1 [MOD p.2.2]
theorem split_energy (D U : Finset ℕ) :
    energy D U = U.card * D.card + (offSet D U).card := by
  unfold energy
  have eq (x y : ℕ) :
      (D.filter fun d => 2*x ≡ 2*y [MOD d]).card =
        (if x = y then D.card else 0) +
        (D.filter fun d => x ≠ y ∧ 2*x ≡ 2*y [MOD d]).card := by
    by_cases e : x = y
    · subst y; simp [Nat.ModEq]
    · simp [e]
  simp_rw [eq, sum_add_distrib]
  simp only [offSet,card_filter,sum_product]
  congr 1
  simp [sum_ite_eq]
private abbrev Edge := ℕ × ℕ × ℕ
private def ends (e : Edge) := (e.1,e.2.1)
private def delta (e : Edge) := 2*max e.1 e.2.1 - 2*min e.1 e.2.1
private def label (e : Edge) := (e.2.2, delta e / e.2.2)
variable {D U : Finset ℕ} {k M s : ℕ}
private theorem valid (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) {e : Edge} (h : e ∈ offSet D U) :
    label e ∈ D ×ˢ Icc 1 (12*k) ∧ stepSize (label e) = delta e := by
  rcases e with ⟨x,y,d⟩
  simp only [offSet,mem_filter,mem_product] at h
  obtain ⟨⟨hx,hy,hd⟩,ne,m⟩ := h
  obtain ⟨a,b⟩ := band d hd
  have dx := mem_Icc.mp (win hx)
  have dy := mem_Icc.mp (win hy)
  have dv : d ∣ 2*max x y - 2*min x y := by
    rcases lt_or_gt_of_ne ne with l | l
    · rw [max_eq_right l.le,min_eq_left l.le]
      exact (Nat.modEq_iff_dvd' (by omega : 2*x ≤ 2*y)).mp m
    · rw [max_eq_left l.le,min_eq_right l.le]
      exact (Nat.modEq_iff_dvd' (by omega : 2*y ≤ 2*x)).mp m.symm
  have eq := Nat.mul_div_cancel' dv
  refine ⟨mem_product.mpr ⟨hd,mem_Icc.mpr ⟨?_,?_⟩⟩,eq⟩
  · exact Nat.pos_of_mul_pos_left (show 0 < d*((2*max x y - 2*min x y)/d) by rw [eq]; omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    simp only [label,delta]
    rw [eq]
    have v : 2*(3*k*M) ≤ d*(12*k) := by
      calc
        _ ≤ 2*(3*k*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.le)
        _ = _ := by ring
    omega
theorem off_sq (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) :
    (offSet D U).card^2 ≤ 2 * U.card^3 * collisions D (12*k) := by
  let E := offSet D U
  let T := (E ×ˢ E).filter fun p => ends p.1 = ends p.2
  have h1 : (E.image ends).card ≤ U.card*U.card := by
    rw [← card_product]
    apply card_le_card
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨hx,(mem_product.mp hy).1⟩
  let code := fun p : Edge × Edge => (p.1.1,decide (p.1.1 < p.1.2.1),label p.1,label p.2)
  have h2 : T.card ≤ (U ×ˢ (univ : Finset Bool) ×ˢ equalProducts D (12*k)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      obtain ⟨a,e⟩ := mem_filter.mp hp
      obtain ⟨u,v⟩ := mem_product.mp a
      obtain ⟨b,c⟩ := valid band win u
      obtain ⟨d,f⟩ := valid band win v
      refine mem_product.mpr ⟨(mem_product.mp (mem_filter.mp u).1).1,
        mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨b,d⟩,?_⟩⟩⟩
      change stepSize (label p.1) = stepSize (label p.2)
      rw [c,f]
      exact congrArg (fun z : ℕ × ℕ => 2*max z.1 z.2 - 2*min z.1 z.2) e
    · rintro ⟨⟨x,y,d⟩,⟨w,z,e⟩⟩ hp ⟨⟨X,Y,D'⟩,⟨W,Z,E'⟩⟩ hq he
      have h := (valid band win (mem_product.mp (mem_filter.mp hp).1).1).2
      have g := (valid band win (mem_product.mp (mem_filter.mp hq).1).1).2
      have eq := (mem_filter.mp hp).2
      have eq' := (mem_filter.mp hq).2
      simp only [ends,Prod.mk.injEq] at eq eq'
      simp only [code,Prod.mk.injEq,decide_eq_decide] at he
      have same := h.symm.trans ((congrArg stepSize he.2.2.1).trans g)
      have ed : d = D' := congrArg Prod.fst he.2.2.1
      have ee : e = E' := congrArg Prod.fst he.2.2.2
      simp only [delta] at same
      simp only [Prod.mk.injEq]
      omega
  refine (Vertical.card_sq_le_image_mul_fiberPairs E ends).trans
    ((Nat.mul_le_mul h1 h2).trans ?_)
  simp only [card_product,card_univ,Fintype.card_bool,collisions]
  exact le_of_eq (by ring)
end
section
variable {D A : Finset ℕ} {k M s C : ℕ}
theorem short_products (D : Finset ℕ) (k : ℕ) :
    (D.card*k)^2 ≤ (products D k).card * collisions D (12*k) := by
  have h := Vertical.card_sq_le_image_mul_fiberPairs (D ×ˢ Icc 1 k) stepSize
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro p hp
  simp only [equalProducts,mem_filter,mem_product,mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.1,by omega⟩,⟨hp.1.2.1,hp.1.2.2.1,by omega⟩⟩,hp.2⟩
private theorem numerical {n u a w e : ℕ}
    (hk : 0 < k) (hc : 0 < C) (sm : u < n)
    (prod : (n*k)^2 ≤ w*(C*n*k))
    (off : a^2 ≤ 2*u^3*(C*n*k))
    (split : e = u*n + a)
    (bad : w^2*k < n*e) : k^5 < 6*C^5*n^2 := by
  have hn : 0 < n := by omega
  have low : n*k ≤ w*C := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn hk)
    calc
      _ = (n*k)^2 := by ring
      _ ≤ _ := prod
      _ = _ := by ring
  have upper : e^2 ≤ 6*C*k*n^4 := by
    have am (x y : ℕ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
      rcases le_total x y with h | h
      · nlinarith [Nat.mul_le_mul_left (y-x) h,Nat.sub_add_cancel h]
      · nlinarith [Nat.mul_le_mul_left (x-y) h,Nat.sub_add_cancel h]
    rw [split]
    calc
      _ ≤ _ := am (u*n) a
      _ ≤ 2*(n*n)^2 + 2*(2*n^3*(C*n*k)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ sm.le) _))
          (Nat.mul_le_mul_left _ (off.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm.le _)))))
      _ ≤ 2*(n*n)^2*(C*k) + 2*(2*n^3*(C*n*k)) :=
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.mul_pos hc hk)) _)
      _ = _ := by ring
  have small : (n*k)^2*k < n*e*C^2 := by
    calc
      _ ≤ (w*C)^2*k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 2)
      _ = w^2*k*C^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right bad (pow_pos hc 2)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    k^5*(n^4*k) = ((n*k)^2*k)^2 := by ring
    _ < (n*e*C^2)^2 := Nat.pow_lt_pow_left small (by decide)
    _ = e^2*(n^2*C^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ upper
    _ = 6*C^5*n^2*(n^4*k) := by ring
theorem band_matching (hk : 0 < k) (hc : 0 < C)
    (band : ∀ d ∈ A, M < 2*d ∧ d ≤ M)
    (size : 6*C^5*A.card^2 ≤ k^5)
    (bound : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  by_contra fail
  have hd (d) (h : d ∈ A) : 0 < d ∧ d ≤ M := by have := band d h; omega
  obtain ⟨D,sub,small,lt⟩ := obstruction hd hk fail
  let U := neighborhood D s (3*k*M)
  have win : U ⊆ window s (3*k*M) := fun _ h => (mem_filter.mp h).1
  have off := off_sq (fun d h => band d (sub h)) win
  have upper := numerical hk hc small
    ((short_products D k).trans (Nat.mul_le_mul_left _ (bound D sub)))
    (off.trans (Nat.mul_le_mul_left _ (bound D sub))) (split_energy D U) lt
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_le_card sub) 2)).trans size)) upper
end
section
private theorem join {A : Finset ℕ} {s a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (l : HasDistinctMultiples (A.filter P) s a)
    (r : HasDistinctMultiples (A.filter fun d => ¬ P d) (s+a) b) :
    HasDistinctMultiples A s (a+b) := by
  obtain ⟨f,hf,lf⟩ := l
  obtain ⟨g,hg,rg⟩ := r
  simp only [window,mem_Icc,mem_filter] at lf rg
  refine ⟨fun x => if P x then f x else g x,?_,?_⟩
  · intro x hx y hy eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact hf (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
    · have := lf x ⟨hx,by assumption⟩
      have := rg y ⟨hy,by assumption⟩
      omega
    · have := rg x ⟨hx,by assumption⟩
      have := lf y ⟨hy,by assumption⟩
      omega
    · exact hg (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
  · intro x hx
    simp only [window,mem_Icc]
    split
    · obtain ⟨bounds,dv⟩ := lf x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
    · obtain ⟨bounds,dv⟩ := rg x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
theorem collision_matching {A : Finset ℕ} {M C k : ℕ} (hk : 0 < k) (hc : 0 < C)
    (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M)
    (size : 6*C^5*A.card^2 ≤ k^5)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (6*k*M) := by
  induction M using Nat.strong_induction_on generalizing A s with
  | h M ih =>
    by_cases m : M = 0
    · refine ⟨id, fun _ _ _ _ h => h, ?_⟩
      intro d h
      have := hd d h
      omega
    let B := A.filter fun d => d ≤ M/2
    let T := A.filter fun d => ¬ d ≤ M/2
    have lo : B ⊆ A := filter_subset _ _
    have hi : T ⊆ A := filter_subset _ _
    have inherit (F : Finset ℕ) (h : F ⊆ A) : 6*C^5*F.card^2 ≤ k^5 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card h) 2)).trans size
    have l : HasDistinctMultiples B s (6*k*(M/2)) :=
      ih (M/2) (by omega) (fun d h => ⟨(hd d (lo h)).1, (mem_filter.mp h).2⟩)
        (inherit B lo) (fun _ h => cost _ (Subset.trans h lo)) s
    have r : HasDistinctMultiples T (s+6*k*(M/2)) (3*k*M) := by
      refine band_matching hk hc ?_ (inherit T hi) ?_ _
      · intro d h
        have := (mem_filter.mp h).2
        exact ⟨by omega, (hd d (hi h)).2⟩
      · intro D sub
        have u := Subset.trans sub hi
        exact cost D u
    obtain ⟨f,inj,valid⟩ := join (A := A) (fun d => d ≤ M/2) l r
    refine ⟨f,inj,?_⟩
    intro d h
    obtain ⟨hw,dv⟩ := valid d h
    have le : 6*k*(M/2) ≤ 3*k*M := by
      rw [show 6*k*(M/2) = 3*k*(2*(M/2)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have e : 6*k*M = 2*(3*k*M) := by ring
    simp only [window,mem_Icc] at hw ⊢
    exact ⟨by omega,dv⟩
end
section
theorem divisor_power (p : ℕ) (hp : 0 < p) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → n.divisors.card^p ≤ B*n := by
  refine ⟨(p^p)^(2^p),pow_pos (pow_pos hp _) _,?_⟩
  intro n hn
  have small (e : ℕ) : (e+1)^p ≤ p^p * 2^e := by
    have h : e+1 ≤ p*(e/p+1) := by
      have := Nat.mod_add_div e p
      have := Nat.mod_lt e hp
      rw [mul_add,mul_one]
      omega
    calc
      _ ≤ (p*(2^(e/p)))^p := Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_left p (Nat.lt_two_pow_self (n := e/p)))) _
      _ = p^p * 2^(p*(e/p)) := by rw [mul_pow,← pow_mul,mul_comm (e/p)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le e p))
  have bound (q : ℕ) (hq : q ∈ n.primeFactors) (e : ℕ) :
      (e+1)^p ≤ (if q < 2^p then p^p else 1)*q^e := by
    split
    · exact (small e).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2^e)^p := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) p
        _ = (2^p)^e := by rw [← pow_mul,mul_comm e, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) e
  rw [Nat.card_divisors hn.ne',← prod_pow]
  refine (Finset.prod_le_prod (fun q hq => bound q hq (n.factorization q))).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  have eq : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [eq]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (pow_pos hp _)
  simpa only [card_range] using card_le_card
    (show (n.primeFactors.filter fun q => q < 2^p) ⊆ range (2^p) from
      fun q h => mem_range.mpr (mem_filter.mp h).2)
end
section
variable {α : Type} [DecidableEq α]
def walks (D : Finset ℕ) (S : Finset α) (f : α → ℕ) :=
  ((D ×ˢ S) ×ˢ (D ×ˢ S)).filter fun w => w.1.1*f w.1.2 = w.2.1*f w.2.2
private theorem double_walk {D : Finset ℕ} {S : Finset α} {f : α → ℕ}
    (pos : ∀ x ∈ S, 0 < f x) :
    (walks D S f).card^2 ≤ D.card *
      (walks D (S ×ˢ S) (fun x => f x.1 * f x.2)).card := by
  let W := walks D S f
  let key := fun w : (ℕ × α) × (ℕ × α) => w.1.1
  have h := Vertical.card_sq_le_image_mul_fiberPairs W key
  have sub : W.image key ⊆ D := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    exact (mem_product.mp (mem_product.mp (mem_filter.mp hw).1).1).1
  refine h.trans (Nat.mul_le_mul (card_le_card sub) ?_)
  apply card_le_card_of_injOn (fun p =>
    ((p.1.2.1,p.1.2.2,p.2.1.2),(p.2.2.1,p.2.2.2,p.1.1.2)))
  · rintro ⟨⟨⟨m,x⟩,d,y⟩,⟨n,u⟩,e,v⟩ hp
    replace hp := mem_filter.mp hp
    simp only [mem_filter,mem_product,W,walks,key] at hp
    obtain ⟨⟨⟨⟨⟨a,b⟩,c,hx⟩,p⟩,⟨⟨⟨_,hu⟩,g,hv⟩,q⟩⟩,rfl⟩ := hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨c,mem_product.mpr ⟨hx,hu⟩⟩,mem_product.mpr ⟨g,mem_product.mpr ⟨hv,b⟩⟩⟩,?_⟩
    change d * (f y * f u) = e * (f v * f x)
    rw [← mul_assoc,← p,← mul_assoc e,← q]
    ring
  · rintro ⟨⟨⟨m,x⟩,d,y⟩,⟨n,u⟩,e,v⟩ hp ⟨⟨⟨m',x'⟩,d',y'⟩,⟨n',u'⟩,e',v'⟩ hq eq
    simp only [mem_coe,mem_filter,mem_product,W,walks,key] at hp hq
    simp only [Prod.mk.injEq] at eq ⊢
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ := eq
    have a := hp.1.1.2.trans hq.1.1.2.symm
    have b := hp.1.2.2.trans hq.1.2.2.symm
    exact ⟨⟨⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.1.1.1.2) a,rfl⟩,rfl,rfl⟩,
      ⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.2.1.1.2) b,rfl⟩,rfl,rfl⟩
private theorem terminal {D : Finset ℕ} {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pd : ∀ d ∈ D, 0 < d) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B) :
    (walks D S f).card ≤ D.card^2 * S.card * B := by
  let code := fun w : (ℕ × α) × (ℕ × α) => (w.1.1,w.2.1,w.1.2)
  have maps : ∀ w ∈ walks D S f, code w ∈ D ×ˢ D ×ˢ S := by
    rintro ⟨⟨d,x⟩,e,y⟩ h
    simp only [walks,mem_filter,mem_product,code] at h ⊢
    exact ⟨h.1.1.1,h.1.2.1,h.1.1.2⟩
  refine (card_le_mul_card_image_of_maps_to maps B ?_).trans
    (by rw [card_product,card_product]; exact le_of_eq (by ring))
  rintro ⟨d,e,x⟩ he
  refine (card_le_card_of_injOn (fun w => w.2.2) ?_ ?_).trans (cap (d*f x/e))
  · rintro ⟨⟨a,u⟩,b,v⟩ h
    replace h := mem_filter.mp h
    simp only [walks,mem_filter,mem_product,code,Prod.mk.injEq] at h
    obtain ⟨⟨⟨_,hb,hv⟩,eq⟩,rfl,rfl,rfl⟩ := h
    exact mem_filter.mpr ⟨hv,by dsimp; rw [eq,Nat.mul_div_cancel_left _ (pd b hb)]⟩
  · rintro ⟨⟨a,u⟩,b,v⟩ h ⟨⟨a',u'⟩,b',v'⟩ h' eq
    have i := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    simp only [code,Prod.mk.injEq] at i ⊢
    exact ⟨⟨i.1,i.2.2⟩,i.2.1,eq⟩
omit [DecidableEq α] in
private theorem fold_cap {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pos : ∀ x ∈ S, 0 < f x) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B)
    (z : ℕ) :
    ((S ×ˢ S).filter fun p => f p.1 * f p.2 = z).card ≤ B^2 * z.divisors.card := by
  let T := (S ×ˢ S).filter fun p => f p.1 * f p.2 = z
  have maps : ∀ p ∈ T, f p.1 ∈ z.divisors := by
    intro p hp
    obtain ⟨a,e⟩ := mem_filter.mp hp
    obtain ⟨u,v⟩ := mem_product.mp a
    exact Nat.mem_divisors.mpr ⟨⟨_,e.symm⟩,e ▸ (Nat.mul_pos (pos _ u) (pos _ v)).ne'⟩
  apply card_le_mul_card_image_of_maps_to maps
  intro d _
  rw [sq]
  refine (card_le_card (t := (S.filter fun x => f x = d) ×ˢ
    (S.filter fun y => f y = z/d)) ?_).trans ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,e⟩ := mem_filter.mp a
    obtain ⟨u,v⟩ := mem_product.mp c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨u,b⟩,mem_filter.mpr
      ⟨v,by rw [← b,← e,Nat.mul_div_cancel_left _ (pos _ u)]⟩⟩
  · rw [card_product]; exact Nat.mul_le_mul (cap _) (cap _)
private theorem power_walk (t : ℕ) {D : Finset ℕ} (pd : ∀ d ∈ D, 0 < d)
    {Δ : ℕ} {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) (B L : ℕ)
    (h : ∀ x ∈ S, 0 < f x ∧ f x ≤ L)
    (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B)
    (div : ∀ z : ℕ, 0 < z → z ≤ L^(2^t) → z.divisors.card ≤ Δ) :
    (walks D S f).card^(2^t) ≤
      D.card^(2^t) * D.card * S.card^(2^t) * B^(2^t) * Δ^(2^t-1) := by
  induction t generalizing α B L with
  | zero =>
    simpa only [pow_zero,pow_one,Nat.sub_self,mul_one,sq] using terminal (D := D) (S := S) (f := f) pd cap
  | succ t ih =>
    let g := fun p : α × α => f p.1 * f p.2
    have pos : ∀ x ∈ S, 0 < f x := fun x hx => (h x hx).1
    have hg (x) (hx : x ∈ S ×ˢ S) : 0 < g x ∧ g x ≤ L^2 := by
      obtain ⟨a,b⟩ := mem_product.mp hx
      rw [sq]
      exact ⟨Nat.mul_pos (pos _ a) (pos _ b),Nat.mul_le_mul (h _ a).2 (h _ b).2⟩
    have hc (z) : ((S ×ˢ S).filter fun p => g p = z).card ≤ B^2*Δ := by
      rcases ((S ×ˢ S).filter fun p => g p = z).eq_empty_or_nonempty with emp | ne
      · rw [emp,card_empty]; exact Nat.zero_le _
      obtain ⟨x,hx⟩ := ne
      obtain ⟨a,rfl⟩ := mem_filter.mp hx
      apply (fold_cap pos cap _).trans
      apply Nat.mul_le_mul_left
      apply div _ (hg x a).1
      exact (hg x a).2.trans (Nat.pow_le_pow_right ((pos _ (mem_product.mp a).1).trans_le
        (h _ (mem_product.mp a).1).2) (by rw [pow_succ]; have := Nat.two_pow_pos t; omega))
    have u := ih (S ×ˢ S) g (B^2*Δ) (L^2) hg hc (by
      rw [← pow_mul,← pow_succ']; exact div)
    rw [pow_succ' 2 t,pow_mul]
    refine (Nat.pow_le_pow_left (double_walk (D := D) pos) _).trans ?_
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [card_product,show 2*2^t-1 = 2^t+(2^t-1) by have := Nat.two_pow_pos t; omega,
      pow_add Δ,mul_pow (B^2),mul_pow S.card,pow_mul D.card,pow_mul S.card,pow_mul B]
    exact le_of_eq (by ring)
theorem collision_moment {D : Finset ℕ} {K Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d)
    (div : ∀ z : ℕ, 0 < z → z ≤ K^(2^t) → z.divisors.card ≤ Δ) :
    (collisions D K)^(2^t) ≤ D.card^(2^t) * D.card * K^(2^t) * Δ^(2^t-1) := by
  have u := power_walk t pd (Icc 1 K) id 1 K (fun x hx => mem_Icc.mp hx)
    (fun z => card_le_one.mpr fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) div
  rw [Nat.card_Icc, Nat.add_sub_cancel,one_pow,mul_one] at u
  exact u
end
section
private theorem bound_collisions {D : Finset ℕ} {K m Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d) (hd : D.card ≤ m^(5*2^t)) (hΔ : 0 < Δ)
    (div : ∀ z : ℕ, 0 < z → z ≤ (12*K)^(2^t) → z.divisors.card ≤ Δ) :
    collisions D (12*K) ≤ (12*m^5*Δ)*D.card*K := by
  let r := 2^t
  apply (Nat.pow_le_pow_iff_left (Nat.two_pow_pos t).ne').mp
  refine (collision_moment t pd div).trans ?_
  calc
    _ ≤ D.card^r * m^(5*r) * (12*K)^r * Δ^r :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
        (Nat.pow_le_pow_right hΔ (Nat.sub_le _ _))
    _ = _ := by
      change _ = (12*m^5*Δ*D.card*K)^r
      rw [pow_mul m]
      simp only [mul_pow]
      ring
theorem moment_scale (t : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n m : ℕ, 0 < m → n ≤ m^(5*2^t) →
      Works n (L*m^(2*2^t+6)) := by
  let r := 2^t
  let h := 2*r+6
  have hr : 0 < r := Nat.two_pow_pos t
  have hh : 2 ≤ h := by unfold h; omega
  have hp : 0 < h*r := Nat.mul_pos (by omega) hr
  obtain ⟨B,hb,div⟩ := divisor_power (h*r) hp
  let J := 6*144*B
  have hj : 0 < J := by unfold J; omega
  refine ⟨6*J^2,by positivity,?_⟩
  intro n m hm hn A M ha _ top lo s
  let K := J^2*m^h
  let Δ := B*(12*J*m)
  have hk : 0 < K := by unfold K; positivity
  have hΔ : 0 < Δ := by unfold Δ; positivity
  have dv (z : ℕ) (hz : 0 < z) (le : z ≤ (12*K)^r) : z.divisors.card ≤ Δ := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    have aux : 12*K ≤ (12*J*m)^h := by
      unfold K
      rw [← mul_assoc, mul_pow (12*J) m h, mul_pow 12 J h]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.le_self_pow (n := h) (by omega) 12) (Nat.pow_le_pow_right hj hh))
    calc
      _ ≤ B*z := div z hz
      _ ≤ B^(h*r)*((12*J*m)^h)^r := Nat.mul_le_mul
        (Nat.le_self_pow hp.ne' _) (le.trans (Nat.pow_le_pow_left aux r))
      _ = _ := by unfold Δ; rw [mul_pow B,pow_mul (12*J*m)]
  rw [mul_assoc 6]
  refine collision_matching (k := K) (C := 12*m^5*Δ) hk (by positivity)
    (fun d a => ⟨by have := lo d a; omega,top d a⟩) ?_ ?_ s
  · have upper : A.card ≤ m^(5*r) := ha.le.trans hn
    have base : 6*(144*B)^5 ≤ J^5 := by
      unfold J
      rw [mul_assoc 6, mul_pow 6]
      exact Nat.mul_le_mul_right _ (by decide : 6 ≤ 6^5)
    calc
      _ ≤ 6*(12*m^5*Δ)^5*(m^(5*r))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
      _ = 6*(144*B)^5 * (J^5*(m^r)^10*m^30) := by
        unfold Δ
        rw [mul_comm 5 r,pow_mul m r]
        ring
      _ ≤ J^5 * (J^5*(m^r)^10*m^30) := Nat.mul_le_mul_right _ base
      _ = K^5 := by
        unfold K h
        rw [pow_add, mul_comm 2 r, pow_mul m r]
        ring
  · intro D sub
    have pd (d) (a : d ∈ D) : 0 < d := by have := lo d (sub a); omega
    exact bound_collisions t pd ((card_le_card sub).trans (ha.le.trans hn)) hΔ dv
private theorem longer {n a b : ℕ} (ab : a ≤ b) (ha : Works n a) : Works n b := by
  intro A M hA top bound lo s
  obtain ⟨f,i,h⟩ := ha A M hA top bound lo s
  refine ⟨f,i,?_⟩
  intro d hd
  obtain ⟨v,dv⟩ := h d hd
  have le := Nat.mul_le_mul_right M ab
  simp only [window,mem_Icc] at v ⊢
  exact ⟨by omega,dv⟩
theorem two_fifths (a b : ℕ) (hb : 0 < b) (cut : 2*b < 5*a) :
    ∃ L : ℕ, 0 < L ∧ ∀ n k : ℕ, n^a ≤ k^b → Works n (L*k) := by
  let t := 6*b
  let r := 2^t
  let h := 2*r+6
  have hr : 0 < r := Nat.two_pow_pos t
  have hh : 0 < h := by unfold h; omega
  have slope : h*b ≤ 5*r*a := by
    have u : 6*b ≤ r := (Nat.lt_two_pow_self (n := t)).le
    unfold h
    nlinarith only [u,Nat.mul_le_mul_left r (show 2*b+1 ≤ 5*a from cut)]
  obtain ⟨L,hL,main⟩ := moment_scale t
  refine ⟨L*2^h,by positivity,?_⟩
  intro n k pow
  rcases Nat.eq_zero_or_pos n with hn | hn
  · intro A M ha hm _ _ _
    have := card_pos.mpr (show A.Nonempty from ⟨M,hm⟩)
    omega
  have hk : 0 < k := by
    by_contra! e
    rw [show k = 0 by omega,zero_pow hb.ne'] at pow
    exact (Nat.not_le_of_gt (pow_pos hn a)) pow
  have v : ∃ m : ℕ, n ≤ m^(5*r) := ⟨n,Nat.le_self_pow (by positivity) n⟩
  let m := Nat.find v
  have bound : n ≤ m^(5*r) := Nat.find_spec v
  have hm : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega,zero_pow (by positivity : 5*r ≠ 0)] at bound
    omega
  have small : m^h ≤ 2^h*k := by
    by_cases one : m = 1
    · rw [one,one_pow]; exact Nat.mul_pos (by positivity) hk
    have prev : (m-1)^(5*r) < n :=
      lt_of_not_ge (Nat.find_min v (show m-1 < m by omega))
    have q : (m-1)^h ≤ k := by
      apply (Nat.pow_le_pow_iff_left hb.ne').mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 0 < m-1) slope).trans
        (by rw [pow_mul]; exact (Nat.pow_le_pow_left prev.le a).trans pow)
    calc
      _ ≤ (2*(m-1))^h := Nat.pow_le_pow_left (by omega) h
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ q
  apply longer _ (main n m hm bound)
  rw [mul_assoc L]
  exact Nat.mul_le_mul_left L small
end
end Erdos709
