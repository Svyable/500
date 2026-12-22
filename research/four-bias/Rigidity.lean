import FourProfiles
import Exact
import Mathlib.Data.Finset.Prod

/-!
# Quadratic rigidity of all four profiles

A strict sign certificate annihilating every quadratic monomial rules out
any nonzero quadratic change that keeps all 512 outputs Boolean.
-/
namespace FourBias
open Finset

def Rigid (f : Input9 → Bool) : Prop :=
  ∀ h : Input9 → Bool, Poly 2 (fun x =>
    (if h x then (1:ℝ) else 0) - (if f x then 1 else 0)) → h = f

def Dual (f : Input9 → Bool) (w : Input9 → ℤ) : Prop :=
  (∀ x, if f x then w x < 0 else 0 < w x) ∧
    ∀ s : Input9, s.card ≤ 2 → (∑ x : Input9, if s ⊆ x then w x else 0) = 0

/-- Ten-bit fields with a bias of 512, indexed by the nine-bit input mask. -/
def decodeWeight (n : ℕ) (x : Input9) : ℤ :=
  (((n >>> (10 * code9 x)) % 1024 : ℕ) : ℤ) - 512

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768
def cert0 : ℕ := 0x8f1fb7edfb815fb815fb7edfb7ee0581605816057edfb7edfb7edef7cdfb7ee057ee057ee057ee3c7edfb7ee0581605816057edc47de0581605816057edc4816058160581605816058160581605816057edfb7edfb815d7815fb7edc48160581605816057ee058160581605816057ee05816057ee0579e217ee057ee058160581605852058160581605816057ee0581605816058160581605815ed711fb7edfc852057edfb81605815f17b6057ee0581605815df8e2057edfb816057edfb7ee057ee057d1ed7edfb816058160581605815cb796057ee0581605815fb816058160581605769fb7ee057ee3c7edfb7edfa7ee057edfb81605815fb7ee058160581605815fb7ee057edfb816057edfb7ee05816057edfb7edfb7ee057edfb81605815fb7ee057edfb81605881fb7ee057edfb816057edfc7ee217edfb7edfc7edfa7ee377ee057e5e5815fb816058160581605815fb7ee0581605755fb815fb81605815cd81605815fb7ee057420581605815fb816058160581605815fb7da058160581605815fb81605815dd81605815fb7ee0b7ee1b815fb815fb816058160581605711fb7ee0581605815fb815fb81605815c8816347edfd7ee057ee0b815fb815fb816058160573dfb7edfd7ee0581605815fb815fd8c205815fc7edfe7f1f2712057ea057120581605816058160581605815fb8160581605816058163c815c4815fb815fb831fa816058160581605815fb816058160581605815fa8160581605816057edfc7edfb7edfa7edfb7e9fe7ee057ee0581605816248160581605816057d5fb7edcc7edfb815fb7edfc85dfb881fb839fc7e9fa7edfb7edfb815e5889fb7edfb7edfb7edfc7edfa7edfb7edfc83dfd7edf57edfd7edf97f1f37f245
theorem dual0 : Dual (tableFn table0) (decodeWeight cert0) := by
  unfold Dual
  constructor <;> decide +kernel

def cert1 : ℕ := 0x8f1fb7edfb815fb869fb7edfb7ee0581605816057edfb7edfb7edfb7edfb7ee057ee057e6057ee057edfb7ee0581605816057edc47a20581605816057edc4816058160581605816058160581605816127edfb7edfb7edd87edfb7edc48160581605816057ee05816057ee057ee3c7ee05816057ee057ee0a7ee057ee057da057ee13816058160581605816057ee05816057ee057ee0581605815e97edfb7edfc82e057edfb81605815fb7ee057ee0581605815fb896057edfb816057edfb7ee057ee2d7b1d87edfb816058160581605815c7796057ee0581605815fb816058160581605731fb7ee057ee3c7edfb7edfb81605815f181605815fb7d2058160581605815fb81605815c4816057edfb7ee05816057edfb7edfb81605815fb81605815fb7ee057edfb8160581dfd81605815f6816057edfc7ee267edfb7edfb7f1f77ee3c7ee057edd4815fb816058160581605815e67ee05816057edfb815fb81605815c481605815fb7ee057ee0581605815fb816058160581605815fb786058160581605815fb81605815db81605815fb7ee227ee057edfb7edfb81605816058160575dfb7ee05816057edfb7edfb81605815f5816237edfa7ee107ee057edfb7edfb81605816057edfb7edfb7ee05816057edfb7edfb84205815fb7edfc7f1f971205712057120581605816058160581605815f78160581605816058163c815de815fb815fb869fb816058160581605815fb816058160581605815fb8160581605816057edfb7edfb7edfb7edfb7f1fa816058160581605816338160581605816057edfb815c9815fb815fb7edfb815fb815fb839fc7f1fa815d5815fb815f4899fc7edfb7edfb791fb7edf9815fb815fc855fc7edf87edfb7edfa7f1f87de45
theorem dual1 : Dual (tableFn table1) (decodeWeight cert1) := by
  unfold Dual
  constructor <;> decide +kernel

def cert2 : ℕ := 0x8c1fc811fc7f1fc811fc7f1fc812047f1fc811fc7f20e812047f204812047f2048120475a04812048c1d8811d081204812047f1e7812048120481204766048120481204812047e2048120481204812047f1fc812047f1fc811fc7f1fc812047f1fc811fc7f2048120481204811fc81204811d081204811fc7f1fc812047b9fc812047f1fc812047f1fc8121a7f20481204811fc811f181204811fc811fc811fb7f1fc7f1df7f1fc811fc7f2047f20481204811fc7f2047f20481204812047f2047f204812048121587a048120481204812047f2047f2048120476dfc7f2047f204811ec741fc7f2047f224811fc7f1fb7f1fc812047f1fc811fc812048120481204811fc7f2047b204812127f1fc8120479dfc812047f1fb7f1fc812047f1fc8122d7f1fc7f1fc7f1fc7f1fc7f2047f207811fc7f1fb87e047f1fc811fb7f1ff7f20c7ba047f204812047f2047f20481204811fc7f20481204742048120484e04811d681204811fc812048120481204812047f2047f20481204789fc7be048120481204812047f2047f1fc812047f1fc7f2047420481204811f37f2047f2048121e811fc7f2048120481204811fb81204811fc81204811fd8120481204811ea811ed7f2047f2247f1fc7f1fd7f20481204811fc811fc7f20f7f1fd7f1fd7f5f97f2047ce0475a04812047f2047f20481204811fc81204812048120481204811d08c1fc811e0855fb812048120481204812047f2047f204812047f1fc7f1fb7f1fc811fb7f1fc7f1fc7f1fd8c1fc7f1fc812048120481204811fc812048120481204811fd8120481204812047f1fc811f385dfc745fb7f1fc811e6811fc811fc811fd7f1fc7f1fd7f1fd7f1f87f1fc7f1fc881fc7f5fb7f1fc7f5f97f5fb7e236
theorem dual2 : Dual (tableFn table2) (decodeWeight cert2) := by
  unfold Dual
  constructor <;> decide +kernel

def cert3 : ℕ := 0x8cdfa7e9fa7e9fa7eacc7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9f67e9ed7e9fa7a5fa7e9f07e9fa7e9fa7e9fa7ea0681a0681a06819e57a60681a0681a06819fa7ea0681a0681a06819fa7e9fa7e9fa7e9e37e9fa7c20681a0681a06819f57be0681a0681a06819fa7ea0681a0681a06819f77e9fa7e9ed7e9fa7e9fa7ea0681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819fa7e9fa791fa7e9fa7e9fa7e9ee7e9fa7e9f07adfa7e9f77e9fa7a5fa7e9faab9fa7e9fa7e9fa7ea367ea0681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819fa7e9fa7e9f87e9fa7c9fa7ea0681a0681a06819f47ea0681a0681a06819fa7ea0681a0681a06819fa7e9fa7e9fa7e9fa7e9fa7ea0681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819e17e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9f57e9fa7ea0681a0681a06819fa7ea0681a0681a06819e57ea0681a0681a06819fa7e9fa7e9e9791fa7e9fa7ea0681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819fa7e9fa799fa7e9fa7d9fa7ea0681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819efab1fa7e9fa7e9fa7ea307e9fa7e9fa7b5fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e9fa7e5fc7ea0681a0681a06819ec7ea0681a0681a06819fa7ea0681a0681a06819fa7e9e87e9fa7e9fa7e9fa7ea0681a0681a06819fa7ea0681a0681a06819fb7ea0681a0681a06819fb7e9fa7e9fb7e9fb7edf67e60681a0681a06819fa7ea0681a0681a06819fa7ea0681a0681a06819fa7e9f77e9fa7e9fa7e9fb7e9fa7e9fa7e9f37e9fb7e9f87c9fa7e9fa7e9f97e9fa7e1fb7e9fb7edf6819fa7e9f97e9f97e69f
theorem dual3 : Dual (tableFn table3) (decodeWeight cert3) := by
  unfold Dual
  constructor <;> decide +kernel

theorem rigid_of_dual {f : Input9 → Bool} {w : Input9 → ℤ}
    (c : Dual f w) : Rigid f := by
  rintro h ⟨p,hp,e⟩
  dsimp only at e
  let v := fun x => (w x : ℝ) *
    ((if h x then (1:ℝ) else 0) - (if f x then 1 else 0))
  have zero : ∑ x, v x = 0 := by
    have r (x) : v x = ∑ s, (if s ⊆ x then (w x : ℝ) else 0) * p s := by
      dsimp [v]
      rw [e,mul_sum]
      simp only [ite_mul,zero_mul,← sum_filter]
      rw [show univ.filter (fun s => s ⊆ x) = x.powerset by ext; simp]
    simp only [r]
    rw [sum_comm]
    apply sum_eq_zero
    intro s _
    rw [← sum_mul]
    by_cases b : s.card ≤ 2
    · have m := congrArg (fun z : ℤ => (z : ℝ)) (c.2 s b)
      push_cast at m
      rw [m,zero_mul]
    simp [hp s (by omega)]
  have nonneg (x) (_ : x ∈ (univ : Finset Input9)) : 0 ≤ v x := by
    have a := c.1 x
    cases b : f x <;> cases d : h x <;> simp [b,d,v] at a ⊢ <;> omega
  funext x
  have a := c.1 x
  have z := (sum_eq_zero_iff_of_nonneg nonneg).mp zero x (mem_univ _)
  cases b : f x <;> cases d : h x <;> simp [b,d,v] at a z ⊢ <;> omega

/-- In coordinates split as nine marked bits and an arbitrary finite set
of extra bits, if all quartic terms are on the marked bits and the
zero slice is rigid, every slice agrees with it. -/
theorem noExtra {ι : Type} {F : Input9 → Finset ι → Bool}
    (p : Input9 → Finset ι → ℝ)
    (degree : ∀ s t, 4 < s.card + t.card → p s t = 0)
    (inside : ∀ s t, s.card + t.card = 4 → t ≠ ∅ → p s t = 0)
    (eval : ∀ x y, (if F x y then (1:ℝ) else 0) =
      ∑ s ∈ x.powerset, ∑ t ∈ y.powerset, p s t)
    (base : Rigid (fun x => F x ∅)) (y : Finset ι) (x : Input9) :
    F x y = F x ∅ := by
  classical
  suffices (fun u => F u y) = (fun u => F u ∅) from congrFun this x
  apply base
  refine ⟨fun s => (∑ t ∈ y.powerset, p s t) - p s ∅, ?_, ?_⟩
  · intro s hs
    dsimp only
    rw [sum_eq_single ∅]
    · exact sub_self _
    · intro t _ ht
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
      by_cases b : s.card + t.card = 4
      · exact inside s t b ht
      exact degree s t (by omega)
    · simp
  · intro u
    simp [eval,sum_sub_distrib]


theorem recover {f : Input9 → Bool} {p : Input9 → ℝ}
    (e : ∀ x, (if f x then (1:ℝ) else 0) = ∑ t ∈ x.powerset, p t)
    (s : Input9) (hs : s.card = 4) : (top f s : ℝ) = -p s := by
  unfold top
  push_cast
  simp only [e]
  have step (x : Input9) : (∑ t ∈ x.powerset, p t) =
      ∑ t, if t ⊆ x then p t else 0 := by
    rw [← sum_filter,show univ.filter (fun t => t ⊆ x) = x.powerset by ext; simp]
  simp only [step,mul_sum]
  rw [sum_comm,sum_eq_single s]
  · rw [sum_eq_single s]
    · norm_num [hs]
    · intro x hx ne
      simp [show ¬s ⊆ x from fun h => ne (Subset.antisymm (mem_powerset.mp hx) h)]
    · simp
  · intro t _ ne
    by_cases b : s ⊆ t
    · apply sum_eq_zero
      intro x hx
      have h : ¬t ⊆ x := fun a => ne (Subset.antisymm (a.trans (mem_powerset.mp hx)) b)
      simp [h]
    obtain ⟨i,hi,hit⟩ := not_subset.mp b
    conv_lhs => arg 1; arg 1; rw [← insert_erase hi]
    rw [sum_powerset_insert (notMem_erase i s),← sum_add_distrib]
    apply sum_eq_zero
    intro x hx
    have m : i ∉ x := fun a => notMem_erase i s (mem_powerset.mp hx a)
    have eq : t ⊆ insert i x ↔ t ⊆ x := by
      refine ⟨fun h j hj => ?_,fun h => h.trans (subset_insert _ _)⟩
      exact (mem_insert.mp (h hj)).resolve_left (by rintro rfl; contradiction)
    rw [card_insert_of_notMem m,pow_succ,if_congr eq rfl rfl]
    ring
  · simp

noncomputable def support4 {ι : Type} [Fintype ι] (p : Input9 → Finset ι → ℝ) :
    Finset (Input9 × Finset ι) := by
  classical
  exact (univ ×ˢ univ).filter fun a => a.1.card + a.2.card = 4 ∧ p a.1 a.2 ≠ 0

theorem lift27 {ι : Type} [Fintype ι] {F : Input9 → Finset ι → Bool}
    (p : Input9 → Finset ι → ℝ)
    (degree : ∀ s t, 4 < s.card + t.card → p s t = 0)
    (eval : ∀ x y, (if F x y then (1:ℝ) else 0) =
      ∑ s ∈ x.powerset, ∑ t ∈ y.powerset, p s t)
    (base : Rigid (fun x => F x ∅) ∧ count (fun x => F x ∅) = 27) :
    27 ≤ (support4 p).card ∧
      ((support4 p).card = 27 → ∀ x y, F x y = F x ∅) := by
  classical
  let f := fun x => F x ∅
  let A := univ.filter fun s => s.card = 4 ∧ top f s ≠ 0
  let B := A.image (fun s => (s,(∅ : Finset ι)))
  have size : B.card = 27 := by
    have a : (A.card : ℤ) = count f := by simp [A,count]
    have k : (A.card : ℤ) = 27 := a.trans base.2
    rw [show B.card = A.card from card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    omega
  have sub : B ⊆ support4 p := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨h,ne⟩ := (mem_filter.mp hs).2
    have r := recover (f:=f) (p:=fun u => p u ∅)
      (fun u => by simpa [f] using eval u ∅) s h
    have nz : p s ∅ ≠ 0 := by intro he; simp [he,ne] at r
    simp [support4,h,nz]
  refine ⟨size ▸ card_le_card sub,fun h x y => noExtra p degree ?_ eval base.1 y x⟩
  intro s t eq ht
  by_contra bad
  have m : (s,t) ∈ support4 p := by simp [support4,eq,bad]
  rw [← eq_of_subset_of_card_le sub (by omega)] at m
  obtain ⟨a,_,r⟩ := mem_image.mp m
  exact ht (congrArg Prod.snd r.symm)

/-- The four explicit base functions, in fixed coordinate order. -/
def Listed (f : Input9 → Bool) : Prop :=
  f = tableFn table0 ∨ f = tableFn table1 ∨ f = tableFn table2 ∨ f = tableFn table3

theorem listed_rigid {f : Input9 → Bool} (h : Listed f) : Rigid f ∧ count f = 27 := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨rigid_of_dual dual0,profile0.2.2.1⟩
  · exact ⟨rigid_of_dual dual1,profile1.2.2.1⟩
  · exact ⟨rigid_of_dual dual2,profile2.2.2.1⟩
  · exact ⟨rigid_of_dual dual3,profile3.2.2.1⟩

/-- Every nonconstant extension in extra variables of any listed table
requires a new fourth-degree monomial. -/
theorem extraCosts {ι : Type} [Fintype ι] {F : Input9 → Finset ι → Bool}
    (p : Input9 → Finset ι → ℝ)
    (degree : ∀ s t, 4 < s.card + t.card → p s t = 0)
    (eval : ∀ x y, (if F x y then (1:ℝ) else 0) =
      ∑ s ∈ x.powerset, ∑ t ∈ y.powerset, p s t)
    (base : Listed (fun x => F x ∅)) (change : ∃ x y, F x y ≠ F x ∅) :
    28 ≤ (support4 p).card := by
  obtain ⟨x,y,ne⟩ := change
  obtain ⟨ge,eq⟩ := lift27 p degree eval (listed_rigid base)
  have : (support4 p).card ≠ 27 := fun h => ne (eq h x y)
  omega

#print axioms extraCosts
#print axioms listed_rigid
end FourBias
