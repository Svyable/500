import TripleWindows
import Density

namespace PrimePatterns.Triples
open Finset PrimePatterns.Selection

def shape (a b : ℕ) : Finset ℕ := {0,a,a+b}

def colors (a m c x : ℕ) := (range c).image fun j => (x+a*(3*j))%m

theorem hit {a L m c : ℕ} (hm : m = L+a) (cop : m.Coprime a)
    (hc : m ≤ 3*c) (z t : ℕ) (ht : t < m) :
    t ∈ colors a m c (z+L) ∨ t ∈ colors a m c z ∨ t ∈ colors a m c (z+a) := by
  let f := fun i => (z+L+a*i)%m
  have inj : Set.InjOn f ↑(range m) := by
    intro i hi j hj he
    have h : a*i ≡ a*j [MOD m] := Nat.ModEq.add_left_cancel' (z+L) he
    have hh : i%m = j%m := Nat.ModEq.cancel_left_of_coprime cop h
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at hh
  have eq : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [card_image_of_injOn inj]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr ht : t ∈ (range m).image f)
  have hh := mem_range.mp hi
  let j := i/3
  have hj : j ∈ range c := mem_range.mpr (by unfold j; omega)
  have cases : i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+1+1 := by unfold j; omega
  unfold f
  rcases cases with h|h|h
  · exact .inl (mem_image.mpr ⟨j,hj,by rw [← h]⟩)
  · refine .inr (.inl (mem_image.mpr ⟨j,hj,?_⟩))
    rw [h,Nat.mul_succ,show z+L+(a*(3*j)+a) = z+a*(3*j)+m by omega,Nat.add_mod_right]
  · refine .inr (.inr (mem_image.mpr ⟨j,hj,?_⟩))
    rw [h,Nat.mul_succ,Nat.mul_succ,show z+L+(a*(3*j)+a+a) = z+a+a*(3*j)+m by omega,
      Nat.add_mod_right]

def deletions (W : Finset ℕ) (a m c t : ℕ) :=
  W.filter (fun x => t ∈ colors a m c x)

theorem color_family {a b c : ℕ} (hab : a.Coprime b)
    (hc : a+b+a ≤ 3*c) (W : Finset ℕ) :
    (∀ t ∈ range (a+b+a), ¬ Contains (W \ deletions W a (a+b+a) c t) (shape a b)) ∧
    (∑ t ∈ range (a+b+a), (deletions W a (a+b+a) c t).card) ≤ c*W.card := by
  let m := a+b+a
  have cop : m.Coprime a := Nat.coprime_add_self_left.mpr (by
    rw [Nat.add_comm a b]
    exact Nat.coprime_add_self_left.mpr hab.symm)
  let F := fun t => W.filter (fun x => t ∈ colors a m c x)
  have per (t) (ht : t ∈ range m) : ¬ Contains (W \ F t) (shape a b) := by
      rintro ⟨z,hz⟩
      have h (x) (hx : x ∈ shape a b) : t ∉ colors a m c (z+x) := by
        obtain ⟨hm,hu⟩ := mem_sdiff.mp (hz x hx)
        exact fun he => hu (mem_filter.mpr ⟨hm,he⟩)
      have h0 := h 0 (by simp [shape])
      rw [Nat.add_zero] at h0
      rcases hit rfl cop hc z t (mem_range.mp ht) with hl|hh|hu
      · exact h (a+b) (by simp [shape]) hl
      · exact h0 hh
      · exact h a (by simp [shape]) hu
  have cnt : (∑ t ∈ range m, (F t).card) ≤ c*W.card := by
    simp only [F,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ W, c := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        have hs : (range m).filter (fun t => t ∈ colors a m c x) ⊆ colors a m c x :=
          fun _ h => (mem_filter.mp h).2
        exact (card_le_card hs).trans (card_image_le.trans (card_range c).le)
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  exact ⟨per,cnt⟩

theorem upper {a b p q c : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hc : a+b+a ≤ 3*c) {W : Finset ℕ} (hw : Costs (shape a b) W p q) :
    (a+b+a)*p < c*q := by
  let m := a+b+a
  obtain ⟨none,cnt⟩ := color_family hab hc W
  have per (t) (ht : t ∈ range m) : p*W.card < q*(deletions W a m c t).card := by
    have h := hw _ sdiff_subset (none t ht)
    rwa [Finset.sdiff_sdiff_eq_self (show deletions W a m c t ⊆ W from filter_subset _ _)] at h
  have h := sum_lt_sum_of_nonempty (show (range m).Nonempty from
    ⟨0,mem_range.mpr (by unfold m; omega)⟩) per
  rw [sum_const,Nat.nsmul_eq_mul,card_range,← Nat.mul_assoc,← Finset.mul_sum] at h
  have h' := lt_of_lt_of_le h (Nat.mul_le_mul_left q cnt)
  rw [Nat.mul_left_comm q c,← Nat.mul_assoc c] at h'
  exact Nat.lt_of_mul_lt_mul_right h'

theorem lower {a b p q c n : ℕ} (hc : 3*c ≤ a+b+a+1)
    (hlt : (a+b+a)*p < c*q) (hn : p*(a+b+a)*(a+b+a)+q*((a+b)*c) < n) :
    Costs (shape a b) (range (n+(a+b+a))) p q := by
  intro B _ hno
  let f := fun x => if x ∈ B then 0 else 1
  have cov : Covers f a (a+b) := by
    intro i
    by_contra! h
    have mem (x) (hx : f x = 0) : x ∈ B := by
      by_contra he
      simp [f,he] at hx
    apply hno
    refine ⟨i,?_⟩
    intro x hx
    simp only [shape,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [Nat.add_zero]
      exact mem _ (by omega)
    · rw [Nat.add_comm]
      exact mem _ (by omega)
    · rw [Nat.add_comm]
      exact mem _ (by omega)
  have h := block_count (Nat.le_add_right a b) cov
    (by intro i; unfold f; split <;> decide) hc n
  let m := a+b+a
  let D := (range (n+m) \ B).card
  have eq : D = ∑ i ∈ range (n+m), f i := by
    have he : range (n+m) \ B = (range (n+m)).filter (fun i => i ∉ B) := by ext; simp
    unfold D
    rw [he,card_filter]
    simp [f]
  have hh : m*(p*n)+n ≤ m*(q*D)+q*((a+b)*c) := by
    calc
      m*(p*n)+n = (m*p+1)*n := by rw [Nat.succ_mul,Nat.mul_assoc]
      _ ≤ (c*q)*n := Nat.mul_le_mul_right n hlt
      _ = q*(n*c) := by ac_rfl
      _ ≤ q*(m*D+(a+b)*c) := Nat.mul_le_mul_left q (by rw [eq]; exact h)
      _ = _ := by rw [Nat.mul_add,Nat.mul_left_comm q m]
  rw [card_range]
  change p*(n+m) < q*D
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  rw [Nat.mul_add p,Nat.mul_add m,show m*(p*m)=p*m*m by ac_rfl]
  change p*m*m+q*((a+b)*c) < n at hn
  omega

theorem reflect_size {a b p q : ℕ} {W : Finset ℕ} (hw : Costs (shape a b) W p q) :
    ∃ A, A.card = W.card ∧ Costs (shape b a) A p q := by
  let R := W.sup id
  let f := fun x => R-x
  have bound (x) (hx : x ∈ W) : x ≤ R := le_sup (f := id) hx
  have hi : Set.InjOn f ↑W := by
    intro x hx y hy he
    have := bound x hx
    have := bound y hy
    unfold f at he
    omega
  refine ⟨_,card_image_of_injOn hi,carry_on hw f hi ?_⟩
  rintro B hb ⟨z,hz⟩
  have hend := hz (a+b) (by simp [shape])
  have := bound _ (hb hend)
  refine ⟨R-(z+(a+b)),?_⟩
  intro x hx
  simp only [shape,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_image.mpr ⟨_,hend,by unfold f; omega⟩
  · exact mem_image.mpr ⟨_,hz a (by simp [shape]),by unfold f; omega⟩
  · exact mem_image.mpr ⟨_,hz 0 (by simp [shape]),by unfold f; omega⟩

theorem reflect {a b p q : ℕ} (h : ∃ W, Costs (shape a b) W p q) :
    ∃ W, Costs (shape b a) W p q := by
  obtain ⟨_,hw⟩ := h
  obtain ⟨A,_,ha⟩ := reflect_size hw
  exact ⟨A,ha⟩

def period (a b : ℕ) := if (a+b+a)%3 = 1 then b+a+b else a+b+a

theorem oriented {a b p q : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hr : (a+b+a)%3 ≠ 1) :
    (∃ W, Costs (shape a b) W p q) ↔ (a+b+a)*p < ((a+b+a+2)/3)*q := by
  constructor
  · rintro ⟨_,hw⟩
    exact upper ha hab (by omega) hw
  · intro h
    exact ⟨_,lower (by omega) h (Nat.lt_succ_self _)⟩

theorem primitive {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∃ W, Costs (shape a b) W p q) ↔ period a b*p < ((period a b+2)/3)*q := by
  unfold period
  split
  · exact (Iff.intro reflect reflect).trans (oriented hb hab.symm (by omega))
  · exact oriented ha hab (by assumption)

def modulus (a b : ℕ) := period (a / a.gcd b) (b / a.gcd b)

theorem finite_sharp {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ W, Costs (shape a b) W p q) ↔ modulus a b*p < ((modulus a b+2)/3)*q := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have eu : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have ev : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have eq : shape a b = dilate g (shape u v) := by
    simp [shape,dilate,Nat.mul_add,eu,ev]
  rw [eq]
  apply Iff.trans _ (primitive hu hv cop)
  constructor
  · rintro ⟨_,hw⟩
    exact remove_scale hg hw
  rintro ⟨W,hw⟩
  have hi : Function.Injective (g * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  refine ⟨_,carry hw _ hi.injOn ?_⟩
  rintro B ⟨z,hz⟩
  refine ⟨g*z,?_⟩
  intro x hx
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨z+w,hz w hw',Nat.mul_add _ _ _⟩

theorem sharp {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (dilate d (shape a b)) p q e) ↔
      modulus a b*p < ((modulus a b+2)/3)*q := by
  rw [dilation_iff (by simp [shape]) (show a ∈ shape a b by simp [shape]) ha hp hq e growth]
  exact finite_sharp ha hb

/-- The base multiple can be chosen before the exponent schedule. -/
theorem multiples {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hlt : modulus a b*p < ((modulus a b+2)/3)*q) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d →
      ∀ e : ℕ → ℕ, (∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) →
        Achievable (dilate d (shape a b)) p q e := by
  obtain ⟨W,hw⟩ := (finite_sharp ha hb).mpr hlt
  refine ⟨_,Nat.factorial_pos W.card,?_⟩
  intro d hd hdv e growth
  exact amplify_witness hq (make_admissible hw hd
    (fun _ h hl => dvd_trans (Nat.dvd_factorial hl.pos h) hdv)) e growth

example : modulus 1 1 = 3 := by decide
example : modulus 1 2 = 5 := by decide
example : modulus 2 1 = 5 := by decide
example : modulus 6 15 = 9 := by decide
example : modulus 1 5 = 11 := by decide

end PrimePatterns.Triples
