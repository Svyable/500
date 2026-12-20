import Dilation
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Rectangle

/-! Integer Helly obstructions for any coprime horizontal and vertical moduli.
The complement is an arbitrary subset of the integers. -/
namespace Atlas426.Newman.BoxGrid
noncomputable section
open Finset
open scoped Classical

def Works (P : ℕ) (S : Finset (Finset ℤ)) : Prop :=
  ∃ C : Set ℤ, (∀ A ∈ S, Tiles A C) ∧ 0 < P ∧
    ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔ (P : ℤ) ∣ t

def Minimal (m P k : ℕ) : Prop :=
  ∃ S : Finset (Finset ℤ), S.card = k ∧ (∀ A ∈ S, A.card = m) ∧
    (∀ T ⊂ S, Works P T) ∧ ¬ Works P S

abbrev Axis (m : ℕ) := ↥m.primeFactors
abbrev Base {m : ℕ} (i : Axis m) := ZMod (i.val ^ m.factorization i.val)

variable {m q r : ℕ} [NeZero m] [NeZero q] [NeZero r]

def readAt (i : Axis m) (x : ZMod m) : Base i := ZMod.equivPi m (NeZero.ne m) x i

lemma power_gt (i : Axis m) : 1 < i.val ^ m.factorization i.val := by
  have hp := Nat.prime_of_mem_primeFactors i.property
  exact one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd
    (NeZero.ne m) (Nat.dvd_of_mem_primeFactors i.property)).ne'

lemma read_sub (i : Axis m) (x y : ZMod m) :
    readAt i (x-y) = readAt i x - readAt i y := by simp [readAt]

lemma read_ext {x y : ZMod m} (h : ∀ i : Axis m, readAt i x = readAt i y) : x = y :=
  (ZMod.equivPi m (NeZero.ne m)).injective (funext h)

structure Data (m q r : ℕ) where
  hv : m.Coprime (q*r)
  vv : q.Coprime r
  hq : 1 < q
  hr : 1 < r

variable (D : Data m q r)

def coords (D : Data m q r) : ZMod (m*(q*r)) ≃+* ZMod m × ZMod q × ZMod r :=
  (ZMod.chineseRemainder D.hv).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.chineseRemainder D.vv))

include D in
omit [NeZero m] [NeZero q] [NeZero r] in
lemma lift3 (x : ZMod m) (u : ZMod q) (v : ZMod r) :
    ∃ a : ℤ, (a : ZMod m) = x ∧ (a : ZMod q) = u ∧ (a : ZMod r) = v := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective ((coords D).symm (x,u,v))
  have e := congrArg (coords D) ha
  rw [map_intCast, RingEquiv.apply_symm_apply] at e
  exact ⟨a,congrArg Prod.fst e,congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2) e⟩

include D in
omit [NeZero m] [NeZero q] [NeZero r] in
lemma zero3 (a : ℤ) :
    ((m*(q*r) : ℕ) : ℤ) ∣ a ↔
      (a : ZMod m) = 0 ∧ (a : ZMod q) = 0 ∧ (a : ZMod r) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← (coords D).injective.eq_iff,
    map_intCast,map_zero]
  change ((a : ZMod m), (a : ZMod q), (a : ZMod r)) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq]

include D in
lemma multiplier (u : ZMod q) (v : ZMod r) :
    ∃ k : ℕ, 0 < k ∧ k.Coprime m ∧ (k : ZMod m) = 1 ∧
      (k : ZMod q) = u ∧ (k : ZMod r) = v := by
  let P := m*(q*r)
  obtain ⟨a,ha⟩ := ZMod.natCast_zmod_surjective ((coords D).symm (1,u,v))
  have e : (coords D) ((↑(a+P) : ZMod (m*(q*r)))) = (1,u,v) := by
    rw [Nat.cast_add,ha,show (P : ZMod (m*(q*r))) = 0 from
      (ZMod.natCast_eq_zero_iff ..).mpr (dvd_refl _),add_zero,RingEquiv.apply_symm_apply]
  rw [map_natCast] at e
  have hm : (↑(a+P) : ZMod m) = 1 := congrArg Prod.fst e
  refine ⟨a+P, show 0 < a+P by have hp : 0 < P := NeZero.pos (m*(q*r)); omega, ?_, hm,
    congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2) e⟩
  exact (ZMod.isUnit_iff_coprime _ _).mp (by rw [hm]; exact isUnit_one)

def flag {α : Type} [Zero α] (n : ℕ) (x : α) : ZMod n := if x = 0 then 0 else 1

abbrev Cell (m : ℕ) := Axis m × Axis m
def pt (D : Data m q r) (e : Cell m) (x : ZMod m) : ℤ :=
  (lift3 D x (flag q (readAt e.1 x)) (flag r (readAt e.2 x))).choose

omit [NeZero q] [NeZero r] in
lemma point (e : Cell m) (x : ZMod m) :
    (pt D e x : ZMod m) = x ∧
    (pt D e x : ZMod q) = flag q (readAt e.1 x) ∧
    (pt D e x : ZMod r) = flag r (readAt e.2 x) :=
  (lift3 D x (flag q (readAt e.1 x)) (flag r (readAt e.2 x))).choose_spec

def tile (D : Data m q r) (e : Cell m) := Finset.univ.image (pt D e)

omit [NeZero q] [NeZero r] in
lemma size (e : Cell m) : (tile D e).card = m := by
  have inj : Function.Injective (pt D e) := by
    intro x y h
    rw [← (point D e x).1,h,(point D e y).1]
  rw [tile,card_image_of_injective _ inj,card_univ,ZMod.card]


/-- A graph of the complement with a single crossed pair of live axes. -/
def spike (i : Axis m) : ZMod m :=
  (ZMod.equivPi m (NeZero.ne m)).symm (Pi.single i 1)

lemma spike_same (i : Axis m) : readAt i (spike i) = 1 := by
  simp [readAt,spike]

lemma spike_diff {i j : Axis m} (ne : i ≠ j) : readAt i (spike j) = 0 := by
  simp [readAt,spike,ne]

def cross (d : Cell m) (u : ZMod q) (v : ZMod r) : ZMod m :=
  (if v = 0 then 0 else spike d.1) + (if u = 0 then 0 else spike d.2)

def witness (d : Cell m) (q r : ℕ) : Set ℤ :=
  {z | (z : ZMod m) = cross d (z : ZMod q) (z : ZMod r)}

omit [NeZero q] [NeZero r] in
lemma axis_left (d : Cell m) (u : ZMod q) (v : ZMod r) {i : Axis m} (hi : i ≠ d.2) :
    readAt i (cross d u v) = if v = 0 then 0 else readAt i (spike d.1) := by
  have hz := spike_diff hi
  unfold readAt at *
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [cross,hu,hv,hz]

omit [NeZero q] [NeZero r] in
lemma axis_right (d : Cell m) (u : ZMod q) (v : ZMod r) {j : Axis m} (hj : j ≠ d.1) :
    readAt j (cross d u v) = if u = 0 then 0 else readAt j (spike d.2) := by
  have hz := spike_diff hj
  unfold readAt at *
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [cross,hu,hv,hz]

include D in
lemma least (d : Cell m) (hd : d.1 ≠ d.2) (t : ℤ) :
    (∀ z : ℤ, z + t ∈ witness d q r ↔ z ∈ witness d q r) ↔ ((m*(q*r) : ℕ) : ℤ) ∣ t := by
  rw [zero3 D]
  constructor
  · intro h
    have pos : (0 : ℤ) ∈ witness d q r := by simp [witness,cross]
    have ht := (h 0).mpr pos
    rw [zero_add] at ht
    have many (k : ℕ) : (↑k : ℤ)*t ∈ witness d q r := by
      induction k with
      | zero => simpa using pos
      | succ k ih => simpa [add_mul] using (h _).mpr ih
    obtain ⟨k,_,_,hk,hq,hr⟩ := multiplier D 0 0
    have hm := many k
    simp only [witness,Set.mem_ofPred_eq,Int.cast_mul,Int.cast_natCast,hk,hq,hr,
      one_mul,zero_mul,cross,ite_true,add_zero] at hm
    have z : cross d (t : ZMod q) (t : ZMod r) = 0 := Eq.trans (Eq.symm ht) hm
    have left := axis_left d (t : ZMod q) (t : ZMod r) hd
    have right := axis_right d (t : ZMod q) (t : ZMod r) hd.symm
    rw [z,spike_same] at left right
    have : Fact (1 < d.1.val ^ m.factorization d.1.val) := ⟨power_gt _⟩
    have : Fact (1 < d.2.val ^ m.factorization d.2.val) := ⟨power_gt _⟩
    refine ⟨hm,?_,?_⟩
    · by_contra hn
      simp [readAt,hn] at right
    · by_contra hn
      simp [readAt,hn] at left
  · rintro ⟨hm,hq,hr⟩ z
    simp [witness,hm,hq,hr]

omit [NeZero q] [NeZero r] in
/-- A missing cell breaks the two-variable dependency cycle. -/
lemma deletion (d e : Cell m) (h₁ : e.1 ≠ d.2) (h₂ : e.2 ≠ d.1) (hne : e ≠ d) :
    Tiles (tile D e) (witness d q r) := by
  intro t
  let F := fun x : ZMod m =>
    cross d ((t : ZMod q) - flag q (readAt e.1 x)) ((t : ZMod r) - flag r (readAt e.2 x))
  let G := fun x : ZMod m => (t : ZMod m) - F x
  have spec (x : ZMod m) : t - pt D e x ∈ witness d q r ↔ x = G x := by
    obtain ⟨hx,hu,hv⟩ := point D e x
    simp only [witness,Set.mem_ofPred_eq,Int.cast_sub,hx,hu,hv]
    change (t : ZMod m) - x = F x ↔ x = (t : ZMod m) - F x
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
  have l (x y : ZMod m) (h : e.1 ≠ d.1 ∨ readAt e.2 x = readAt e.2 y) :
      readAt e.1 (G x) = readAt e.1 (G y) := by
    unfold G F
    rw [read_sub,read_sub,axis_left _ _ _ h₁,axis_left _ _ _ h₁]
    rcases h with h|h
    · simp [spike_diff h]
    · rw [h]
  have r' (x y : ZMod m) (h : e.2 ≠ d.2 ∨ readAt e.1 x = readAt e.1 y) :
      readAt e.2 (G x) = readAt e.2 (G y) := by
    unfold G F
    rw [read_sub,read_sub,axis_right _ _ _ h₂,axis_right _ _ _ h₂]
    rcases h with h|h
    · simp [spike_diff h]
    · rw [h]
  have const (x y : ZMod m) : G (G (G x)) = G (G (G y)) := by
    have both : readAt e.1 (G (G x)) = readAt e.1 (G (G y)) ∧
        readAt e.2 (G (G x)) = readAt e.2 (G (G y)) := by
      by_cases h : e.1 = d.1
      · have n : e.2 ≠ d.2 := fun k => hne (Prod.ext h k)
        exact ⟨l _ _ (.inr (r' _ _ (.inl n))), r' _ _ (.inl n)⟩
      exact ⟨l _ _ (.inl h), r' _ _ (.inr (l _ _ (.inl h)))⟩
    change (t : ZMod m) - F (G (G x)) = (t : ZMod m) - F (G (G y))
    unfold F
    rw [both.1,both.2]
  refine ⟨pt D e (G (G (G 0))), ⟨mem_image_of_mem _ (mem_univ _),
    (spec _).mpr (const 0 (G 0))⟩, ?_⟩
  rintro a ⟨ha,hc⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  have hx := (spec x).mp hc
  have eq := const x 0
  rw [← hx,← hx,← hx] at eq
  exact congrArg (pt D e) eq


/- A P-periodic complement respects equality in all three CRT coordinates. -/
include D in
omit [NeZero m] [NeZero q] [NeZero r] in
lemma transfer {C : Set ℤ}
    (per : ∀ t : ℤ, ((m*(q*r) : ℕ) : ℤ) ∣ t → ∀ z, z + t ∈ C ↔ z ∈ C)
    {x y : ℤ} (hm : (x : ZMod m) = y) (hq : (x : ZMod q) = y)
    (hr : (x : ZMod r) = y) (hy : y ∈ C) : x ∈ C := by
  have h : ((m*(q*r) : ℕ) : ℤ) ∣ (x-y) := by
    rw [zero3 D]
    simp only [Int.cast_sub,hm,hq,hr,sub_self,and_self]
  simpa using (per _ h y).mpr hy

/-- Dilation transports an actual tile difference to a proposed collision. -/
lemma force {C : Set ℤ}
    (per : ∀ t : ℤ, ((m*(q*r) : ℕ) : ℤ) ∣ t → ∀ z, z + t ∈ C ↔ z ∈ C)
    {e : Cell m} (ht : Tiles (tile D e) C)
    {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (l : readAt e.1 x = readAt e.1 y → (x : ZMod q) = y)
    (b : readAt e.2 x = readAt e.2 y → (x : ZMod r) = y) :
    (x : ZMod m) = y := by
  let z : ZMod m := (x : ZMod m) - y
  obtain ⟨k,hk,hc,km,kq,kr⟩ := multiplier D ((x : ZMod q)-y) ((x : ZMod r)-y)
  have un := (tiles_dilate ht k hk (by rw [size]; exact hc) x)
  have p0 : x - (k : ℤ)*pt D e 0 ∈ C := by
    apply transfer D per _ _ _ hx
    · simp [(point D e 0).1]
    · simp [(point D e 0).2.1,flag,readAt]
    · simp [(point D e 0).2.2,flag,readAt]
  have pz : x - (k : ℤ)*pt D e z ∈ C := by
    apply transfer D per _ _ _ hy
    · simp [km,(point D e z).1,z]
    · rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,kq,(point D e z).2.1]
      unfold flag z
      rw [read_sub,sub_eq_zero]
      split
      · rename_i eq
        simp [l eq]
      · simp
    · rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,kr,(point D e z).2.2]
      unfold flag z
      rw [read_sub,sub_eq_zero]
      split
      · rename_i eq
        simp [b eq]
      · simp
  have eq : pt D e z = pt D e 0 :=
    un.unique ⟨mem_image_of_mem _ (mem_univ _),pz⟩ ⟨mem_image_of_mem _ (mem_univ _),p0⟩
  apply sub_eq_zero.mp
  change z = 0
  exact (point D e z).1.symm.trans ((congrArg (fun w : ℤ => (w : ZMod m)) eq).trans
    (point D e 0).1)

lemma graph {C : Set ℤ}
    (per : ∀ t : ℤ, ((m*(q*r) : ℕ) : ℤ) ∣ t → ∀ z, z + t ∈ C ↔ z ∈ C)
    {e : Cell m} (ht : Tiles (tile D e) C) :
    ∃ g : ZMod q → ZMod r → ZMod m,
      ∀ x : ℤ, x ∈ C ↔ (x : ZMod m) = g x x := by
  have ex (u : ZMod q) (v : ZMod r) :
      ∃ c : ℤ, c ∈ C ∧ (c : ZMod q) = u ∧ (c : ZMod r) = v := by
    obtain ⟨x,_,xu,xv⟩ := lift3 D 0 u v
    obtain ⟨k,hk,hc,_,kq,kr⟩ := multiplier D 0 0
    obtain ⟨a,⟨_,h⟩,_⟩ := tiles_dilate ht k hk (by rw [size]; exact hc) x
    exact ⟨_,h,by simp [xu,kq],by simp [xv,kr]⟩
  choose c hh hu hv using ex
  refine ⟨fun u v => (c u v : ZMod m),fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · exact force D per ht hx (hh _ _) (fun _ => (hu _ _).symm) (fun _ => (hv _ _).symm)
  · exact transfer D per hx (hu _ _).symm (hv _ _).symm (hh _ _)


def family (D : Data m q r) (S : Finset (Axis m)) :=
  (S ×ˢ Sᶜ).image (tile D)


/-- Every full-family complement periodic modulo mqr loses a whole factor. -/
theorem period_drop (S : Finset (Axis m)) (hs : S.Nonempty) (hc : Sᶜ.Nonempty)
    {C : Set ℤ} (ht : ∀ A ∈ family D S, Tiles A C)
    (per : ∀ t : ℤ, ((m*(q*r) : ℕ) : ℤ) ∣ t → ∀ z, z + t ∈ C ↔ z ∈ C) :
    (∀ z : ℤ, z + (m : ℤ)*r ∈ C ↔ z ∈ C) ∨ (∀ z : ℤ, z + (m : ℤ)*q ∈ C ↔ z ∈ C) := by
  by_contra badPeriod
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hc
  have : Nonempty ↥S := ⟨⟨a,ha⟩⟩
  have : Nonempty ↥(Sᶜ : Finset (Axis m)) := ⟨⟨b,hb⟩⟩
  have all (i : ↥S) (j : ↥(Sᶜ : Finset (Axis m))) : Tiles (tile D (i.val,j.val)) C :=
    ht _ (mem_image_of_mem _ (mem_product.mpr ⟨i.property,j.property⟩))
  obtain ⟨g,hg⟩ := graph D per (all ⟨a,ha⟩ ⟨b,hb⟩)
  let G : DilationGrid.Graph ↥S ↥(Sᶜ : Finset (Axis m)) (ZMod q) (ZMod r) :=
    ⟨fun u v i => (readAt i.val (g u v)).val, fun u v j => (readAt j.val (g u v)).val⟩
  have inj {u w : ZMod q} {v z : ZMod r}
      (h : (G.row u v,G.col u v) = (G.row w z,G.col w z)) : g u v = g w z := by
    apply read_ext
    intro i
    have : NeZero (i.val ^ m.factorization i.val) := ⟨by have := power_gt i; omega⟩
    apply ZMod.val_injective _
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i,mem_compl.mpr hi⟩
  have sep : ∀ i j, DilationGrid.Separates G i j := by
    intro i j u v w z ne
    by_contra bad
    obtain ⟨x,xm,xq,xr⟩ := lift3 D (g u v) u v
    obtain ⟨y,ym,yq,yr⟩ := lift3 D (g w z) w z
    have hx := (hg x).mpr (by rw [xm,xq,xr])
    have hy := (hg y).mpr (by rw [ym,yq,yr])
    have eq := force D per (all i j) hx hy (by
      rw [xm,ym,xq,yq]
      intro e
      exact Classical.byContradiction fun n => bad (.inl ⟨congrArg ZMod.val e,n⟩)) (by
      rw [xm,ym,xr,yr]
      intro e
      exact Classical.byContradiction fun n => bad (.inr ⟨congrArg ZMod.val e,n⟩))
    rw [xm,ym] at eq
    apply ne
    apply Prod.ext
    · exact Classical.byContradiction fun n => bad (.inl ⟨by simp [G,eq],n⟩)
    · exact Classical.byContradiction fun n => bad (.inr ⟨by simp [G,eq],n⟩)
  apply DilationGrid.collapse G sep
  constructor
  · by_contra no
    have same (u w : ZMod q) (v : ZMod r) : g u v = g w v :=
      inj (Classical.byContradiction fun h => no ⟨u,w,v,h⟩)
    apply badPeriod
    left
    intro x
    rw [hg,hg]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,mul_zero,add_zero]
    exact congrArg (fun y => (x : ZMod m) = y) (same _ _ _)
  · by_contra no
    have same (u : ZMod q) (v z : ZMod r) : g u v = g u z :=
      inj (Classical.byContradiction fun h => no ⟨u,v,z,h⟩)
    apply badPeriod
    right
    intro x
    rw [hg,hg]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,mul_zero,add_zero]
    exact congrArg (fun y => (x : ZMod m) = y) (same _ _ _)

lemma impossible (S : Finset (Axis m)) (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ¬ Works (m*(q*r)) (family D S) := by
  rintro ⟨C,ht,_,per⟩
  have shorter {k : ℕ} (hk : k < q*r) (hk0 : 0 < k)
      (h : ∀ z : ℤ, z + (m : ℤ)*k ∈ C ↔ z ∈ C) : False := by
    have dvd := (per _).mp h
    rw [← Nat.cast_mul,Int.natCast_dvd_natCast] at dvd
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left hk (NeZero.pos m)))
      (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos m) hk0) dvd)
  rcases period_drop D S hs hc ht (fun t => (per t).mpr) with h|h
  · exact shorter (by simpa using Nat.mul_lt_mul_of_pos_right D.hq (NeZero.pos r)) (NeZero.pos r) h
  · exact shorter (by simpa using Nat.mul_lt_mul_of_pos_left D.hr (NeZero.pos q)) (NeZero.pos q) h

include D in
theorem rectangle (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (sum : a+b = m.primeFactors.card) : Minimal m (m*(q*r)) (a*b) := by
  have card : Fintype.card (Axis m) = a+b := by rw [sum]; exact Fintype.card_coe _
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Axis m))) (n := a) (by rw [card_univ,card]; omega)
  have hc : Sᶜ.card = b := by rw [card_compl,card,hs]; omega
  have no := impossible D S (card_pos.mp (hs.symm ▸ ha : 0 < S.card))
    (card_pos.mp (hc.symm ▸ hb : 0 < Sᶜ.card))
  let E := S ×ˢ Sᶜ
  have omitOne (d : Cell m) (hd : d ∈ E) (T : Finset (Finset ℤ))
      (hT : ∀ A ∈ T, ∃ e ∈ E, e ≠ d ∧ tile D e = A) : Works (m*(q*r)) T := by
    have side {i j : Axis m} (hi : i ∈ S) (hj : j ∈ Sᶜ) : i ≠ j :=
      fun h => (mem_compl.mp hj) (h ▸ hi)
    obtain ⟨di,dj⟩ := mem_product.mp hd
    refine ⟨witness d q r,?_,NeZero.pos _,least D d (side di dj)⟩
    intro A hA
    obtain ⟨e,he,ne,rfl⟩ := hT _ hA
    obtain ⟨ei,ej⟩ := mem_product.mp he
    exact deletion D d e (side ei dj) (side di ej).symm ne
  refine ⟨family D S,?_,?_,?_,no⟩
  · have inj : Set.InjOn (tile D) (↑E) := by
      intro d hd e he eq
      by_contra ne
      apply no
      apply omitOne d hd
      intro A hA
      obtain ⟨c,hc',rfl⟩ := mem_image.mp hA
      by_cases h : c = d
      · exact ⟨e,he,Ne.symm ne,eq.symm.trans (congrArg (tile D) h.symm)⟩
      exact ⟨c,hc',h,rfl⟩
    change (E.image (tile D)).card = _
    rw [card_image_iff.mpr inj]
    unfold E
    rw [card_product,hs,hc]
  · intro A hA
    obtain ⟨e,_,rfl⟩ := mem_image.mp hA
    exact size D e
  · intro T hT
    obtain ⟨A,hA,hn⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hT)
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hA
    apply omitOne d hd
    intro B hB
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hT.1 hB)
    exact ⟨e,he,fun h => hn (h ▸ hB),rfl⟩

lemma halves (w : ℕ) : (w/2)*((w+1)/2) = w*w/4 := by
  let k := w/2
  have h : w = k+k ∨ w = k+k+1 := by unfold k; omega
  rcases h with h|h
  · rw [show w/2 = k from rfl,show (w+1)/2 = k by omega,h]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  · rw [show w/2 = k from rfl,show (w+1)/2 = k+1 by omega,h]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

include D in
theorem balanced (hw : 2 ≤ m.primeFactors.card) :
    Minimal m (m*(q*r)) (m.primeFactors.card*m.primeFactors.card/4) := by
  rw [← halves]
  exact rectangle D _ _ (by omega) (by omega) (by omega)

/-- The multiplier need not be the successor of the tile size. -/
theorem quadratic {M N : ℕ} (co : M.Coprime N) (hw : 2 ≤ M.primeFactors.card)
    (hn : 2 ≤ N.primeFactors.card) :
    Minimal M (M*N) (M.primeFactors.card*M.primeFactors.card/4) := by
  have m0 : M ≠ 0 := by rintro rfl; simp at hw
  have n0 : N ≠ 0 := by rintro rfl; simp at hn
  have : NeZero M := ⟨m0⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < N.primeFactors.card by omega)
  have prime := Nat.prime_of_mem_primeFactors hp
  let Q := p ^ N.factorization p
  let R := N / Q
  have eq : Q * R = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have pos := prime.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
  have hq : 1 < Q := one_lt_pow₀ prime.one_lt pos.ne'
  have hr : 1 < R := by
    have h0 : R ≠ 0 := by intro h; rw [h,mul_zero] at eq; exact n0 eq.symm
    have h1 : R ≠ 1 := by
      intro h
      rw [h,mul_one] at eq
      rw [← eq] at hn
      unfold Q at hn
      rw [Nat.primeFactors_prime_pow pos.ne' prime,card_singleton] at hn
      omega
    exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr h0) (Ne.symm h1)
  have : NeZero Q := ⟨by omega⟩
  have : NeZero R := ⟨(lt_trans Nat.zero_lt_one hr).ne'⟩
  have d : Data M Q R := ⟨by rw [eq]; exact co,
    (Nat.coprime_ordCompl prime n0).pow_left _,hq,hr⟩
  simpa only [eq] using balanced d hw

theorem successor {M : ℕ} (hw : 2 ≤ M.primeFactors.card)
    (hn : 2 ≤ (M+1).primeFactors.card) :
    Minimal M (M*(M+1)) (M.primeFactors.card*M.primeFactors.card/4) :=
  quadratic (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) hw hn

lemma odd_support (w : ℕ) : ∃ t : ℕ, Odd t ∧ t.primeFactors.card = w := by
  induction w with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ w ih =>
    obtain ⟨t,ht,hw⟩ := ih
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (t+3)
    have fresh : p ∉ t.primeFactors := fun h => by have := Nat.le_of_mem_primeFactors h; omega
    refine ⟨p*t,(prime.odd_of_ne_two (by omega)).mul ht,?_⟩
    rw [Nat.primeFactors_mul prime.ne_zero (by obtain ⟨j,rfl⟩ := ht; omega),prime.primeFactors,
      singleton_union,card_insert_of_notMem fresh,hw]

/-- Every support size occurs, already on odd squares. -/
theorem infinite_family (w : ℕ) (hw : 2 ≤ w) :
    ∃ M : ℕ, M.primeFactors.card = w ∧ Minimal M (M*(M+1)) (w*w/4) := by
  obtain ⟨t,⟨k,rfl⟩,ht⟩ := odd_support w
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at ht
    omega
  let M := (2*k+1)^2
  let R := 2*(k*k+k)+1
  have hm : M.primeFactors.card = w := by unfold M; rw [Nat.primeFactors_pow _ (by decide),ht]
  have hr : 1 < R := by unfold R; omega
  have eq : M+1 = 2*R := by unfold M R; ring
  have : NeZero M := ⟨by unfold M; positivity⟩
  have : NeZero R := ⟨by omega⟩
  have d : Data M 2 R := ⟨by rw [← eq]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _),
    Nat.coprime_two_left.mpr ⟨_,rfl⟩,by decide,hr⟩
  refine ⟨M,hm,?_⟩
  rw [eq,← hm]
  exact balanced d (by omega)

theorem beats_linear (c : ℕ) :
    ∃ M k : ℕ, Minimal M (M*(M+1)) k ∧ c*M.primeFactors.card < k := by
  obtain ⟨M,hm,h⟩ := infinite_family (4*c+2) (by omega)
  refine ⟨M,_,h,?_⟩
  rw [hm]
  have id : (4*c+2)*(4*c+2) = 4*(c*(4*c+2)) + 8*c+4 := by ring
  rw [id]
  omega

#print axioms period_drop
#print axioms rectangle
#print axioms quadratic
#print axioms successor
#print axioms infinite_family
#print axioms beats_linear
end
end Atlas426.Newman.BoxGrid
