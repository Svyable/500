import Cross

namespace Markov

private theorem primeBelow (n : Nat) (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  by_cases test : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
  · obtain ⟨d,hd,one,ne⟩ := test
    have := Nat.le_of_dvd (show 0 < n by omega) hd
    have nz : d ≠ 0 := by intro e; subst d; simp at hd; omega
    obtain ⟨p,hp,pd⟩ := primeBelow d (by omega)
    exact ⟨p,hp,Nat.dvd_trans pd hd⟩
  · exact ⟨n,⟨h,fun d hd => by
      by_cases e : d = 1
      · exact .inl e
      · exact .inr (Classical.byContradiction (fun ne => test ⟨d,hd,e,ne⟩))⟩,Nat.dvd_refl n⟩
termination_by n
decreasing_by omega

private theorem bez (a b : Nat) : ∃ u v : Int, u*a+v*b = ↑(Nat.gcd a b) := by
  by_cases h : a = 0
  · subst a; exact ⟨0,1,by simp⟩
  obtain ⟨u,v,e⟩ := bez (b%a) a
  have t := congrArg Int.ofNat (Nat.div_add_mod b a)
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at t
  refine ⟨v-u*(b/a : Nat),u,?_⟩
  rw [Nat.gcd_rec, ← e]
  have := congrArg (fun x => u*x) t
  grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem inverse {a b m : Nat} (h : Triple a b m) :
    ∃ u v : Int, u*a+v*((m:Int)*m) = 1 := by
  obtain ⟨ha,hab,bm,he⟩ := h
  have x := congrArg Int.ofNat he
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x
  have cop : Nat.Coprime a m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have := Nat.gcd_pos_of_pos_left m ha
    apply Classical.byContradiction
    intro bad
    obtain ⟨p,hp,pd⟩ := primeBelow (Nat.gcd a m) (by omega)
    exact (units (by omega) (by omega) (by omega) x hp
      (Int.ofNat_dvd.mpr (Nat.dvd_trans pd (Nat.gcd_dvd_right a m)))).1
        (Int.ofNat_dvd.mpr (Nat.dvd_trans pd (Nat.gcd_dvd_left a m)))
  obtain ⟨u,v,e⟩ := bez a (m*m)
  have g : a.gcd (m*m) = 1 := by simpa [Nat.pow_two] using (cop.pow_right 2).gcd_eq_one
  rw [g,Int.natCast_mul] at e
  exact ⟨u,v,e⟩

def Short (a b m : Nat) (t : Int) : Prop :=
  0 < a ∧ a ≤ b ∧ 2*a*b ≤ m ∧ (m:Int)*m ∣ t*a-b

def Root (m : Nat) (t : Int) : Prop := (m:Int)*m ∣ t*t-3*m*t+1

private theorem exchange {a b m t : Int} (h : m*m ∣ t*a-b) :
    m*m ∣ a*a*(t*t-3*m*t+1) - (a*a+b*b-3*m*a*b) := by
  rw [show a*a*(t*t-3*m*t+1) - (a*a+b*b-3*m*a*b) = (t*a-b)*(t*a+b-3*m*a) by grind]
  exact Int.dvd_mul_of_dvd_left h

private theorem cancelUnit {a M x u v : Int} (e : u*a+v*M = 1)
    (d : M ∣ a*x) : M ∣ x := by
  have eq : x = u*(a*x)+M*(v*x) := by have := congrArg (fun t => t*x) e; grind
  exact eq.symm ▸ (Int.dvd_add (Int.dvd_mul_of_dvd_right d) (Int.dvd_mul_right M (v*x)))

theorem to_root {a b m : Nat} (hm : 2 ≤ m) (h : Triple a b m) :
    ∃ t, Root m t ∧ Short a b m t := by
  obtain ⟨u,v,e⟩ := inverse h
  obtain ⟨ha,ab,bm,he⟩ := h
  have x := congrArg Int.ofNat he
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x
  have lim := half (by omega) (by omega) (by omega) (by omega) x
  have rel : (m:Int)*m ∣ (u*b)*a-b := by
    refine ⟨-v*b,?_⟩
    have := congrArg (fun y : Int => y*b) e
    grind
  refine ⟨u*b, ?_, ha, ab, ?_, rel⟩
  · have neg : (m:Int)*m ∣ (a:Int)*a+(b:Int)*b-3*m*a*b := ⟨-1, by grind⟩
    have d := Int.dvd_add (exchange rel) neg
    rw [Int.sub_add_cancel,Int.mul_assoc] at d
    exact cancelUnit e (cancelUnit e d)
  · rw [Nat.mul_assoc]; omega

private theorem liftSmall {a b m : Int} (ha : 1 ≤ a) (ab : a ≤ b) (lim : 2*a*b ≤ m)
    (dv : m*m ∣ a*a+b*b-3*m*a*b) : a*a+b*b+m*m = 3*m*a*b := by
  have bp := Int.mul_pos (show 0 < a by omega) (show 0 < b by omega)
  have hm : 0 < m := by grind
  have mp := Int.mul_pos hm hm
  have aa := Int.mul_pos (show 0 < a by omega) (show 0 < a by omega)
  have bb := Int.mul_pos (show 0 < b by omega) (show 0 < b by omega)
  have left := Int.mul_le_mul_of_nonneg_left lim (show 0 ≤ m by omega)
  have right := Int.mul_le_mul_of_nonneg_left lim (show 0 ≤ a*b by omega)
  have := Int.mul_le_mul ha ha (by omega) (by omega)
  have := Int.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ b by omega) (by omega) (by omega)
  have := Int.mul_nonneg (show 0 ≤ a*a-1 by grind) (show 0 ≤ b*b-1 by grind)
  have := Int.mul_le_mul (show 1 ≤ a*b by omega) (show 1 ≤ a*b by omega) (by omega) (by omega)
  have pos : 0 < 3*m*a*b-a*a-b*b := by grind
  have hi : 3*m*a*b-a*a-b*b < 2*(m*m) := by grind
  obtain ⟨k,hk⟩ := dv
  have eq : k = -1 := by
    by_cases lo : k ≤ -2
    · have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt mp)
      grind
    by_cases up : 0 ≤ k
    · have := Int.mul_nonneg (Int.le_of_lt mp) up
      grind
    omega
  subst k
  grind

theorem of_root {a b m : Nat} {t : Int} (r : Root m t) (s : Short a b m t) :
    Triple a b m := by
  obtain ⟨ha,ab,lim,rel⟩ := s
  have d := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := (a:Int)*a) r) (exchange rel)
  rw [show ∀ u v : Int, u - (u - v) = v from fun _ _ => by omega] at d
  have ii := Int.ofNat_le.mpr lim
  simp only [Int.natCast_mul] at ii
  have eq := liftSmall (by omega) (by omega) ii d
  have := Nat.mul_le_mul_right b ha
  refine ⟨ha,ab,by grind,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_mul, Int.natCast_add]
  exact eq

theorem triple_iff_root {a b m : Nat} (hm : 2 ≤ m) :
    Triple a b m ↔ ∃ t, Root m t ∧ Short a b m t :=
  ⟨to_root hm, fun ⟨_,r,s⟩ => of_root r s⟩

private theorem different {a b c d m : Nat} (h : Triple a b m) (g : Triple c d m)
    (lt : a < c) (div : (m:Int)*m ∣ (b:Int)*c-(a:Int)*d) : False := by
  obtain ⟨ha,ab,bm,he⟩ := h
  obtain ⟨_,cd,dm,hf⟩ := g
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y
  have db := reverseOrder (by omega) (by omega) (by omega) (by omega) (by omega) x y
  have := Int.mul_lt_mul_of_pos_left (show (a:Int) < c by omega) (show (0:Int) < b by omega)
  have := Int.mul_lt_mul_of_pos_right db (show (0:Int) < a by omega)
  have := Int.mul_pos (show (0:Int) < a by omega) (show (0:Int) < d by omega)
  have := Int.mul_le_mul (show (b:Int) ≤ m by omega) (show (c:Int) ≤ m by omega)
    (by omega) (by omega)
  have := Int.le_of_dvd (by grind) div
  grind

theorem same_slope_iff {a b c d m : Nat} {t u : Int}
    (rt : Root m t) (st : Short a b m t) (ru : Root m u) (su : Short c d m u) :
    (m:Int)*m ∣ t-u ↔ a = c ∧ b = d := by
  have h := of_root rt st
  have g := of_root ru su
  have l := st.2.2.2
  have r := su.2.2.2
  constructor
  · intro eq
    have det : (m:Int)*m ∣ (b:Int)*c-(a:Int)*d := by
      rw [show (b:Int)*c-(a:Int)*d = (t-u)*(a*c)-(t*a-b)*c+(u*c-d)*a by grind]
      exact Int.dvd_add (Int.dvd_sub (Int.dvd_mul_of_dvd_left eq)
        (Int.dvd_mul_of_dvd_left l)) (Int.dvd_mul_of_dvd_left r)
    rcases Nat.lt_trichotomy a c with lt|e|gt
    · exact False.elim (different h g lt det)
    · subst c; exact ⟨rfl,sameLeft h g⟩
    · apply False.elim
      apply different g h gt
      rw [show (d:Int)*a-(c:Int)*b = -((b:Int)*c-(a:Int)*d) by grind]
      exact Int.dvd_neg.mpr det
  · rintro ⟨rfl,rfl⟩
    obtain ⟨i,j,eq⟩ := inverse h
    apply cancelUnit eq
    rw [show (a:Int)*(t-u) = (t*a-b)-(u*a-b) by grind]
    exact Int.dvd_sub l r

/-- A single small positive multiple of a modular root. -/
def Active (m : Nat) (t : Int) : Prop :=
  Root m t ∧ ∃ a : Nat, 0 < a ∧
    let b := (t*a % ((m:Int)*m)).toNat
    a ≤ b ∧ 2*a*b ≤ m

theorem active_iff {m : Nat} (hm : 2 ≤ m) (t : Int) :
    Active m t ↔ Root m t ∧ ∃ a b, Short a b m t := by
  have mm := Int.mul_le_mul (show (2:Int) ≤ m by omega) (show (2:Int) ≤ m by omega)
    (by omega) (by omega)
  constructor
  · rintro ⟨r,a,ha,ab,cap⟩
    refine ⟨r,a,_,ha,ab,cap,?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.dvd_iff_emod_eq_zero,
        ← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
  · rintro ⟨r,a,b,ha,ab,cap,rel⟩
    have := Nat.mul_le_mul_right b ha
    have bm : b ≤ m := by grind
    have := Int.mul_le_mul_of_nonneg_left (show (2:Int) ≤ m by omega) (show (0:Int) ≤ m by omega)
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (show (0:Int) ≤ b by omega) (by grind)] at rel
    refine ⟨r,a,ha,?_⟩
    simpa only [rel,Int.toNat_natCast] using (show a ≤ b ∧ 2*a*b ≤ m from ⟨ab,cap⟩)

theorem uniqueness_iff {m : Nat} (hm : 2 ≤ m) :
    (∀ a b c d, Triple a b m → Triple c d m → a = c ∧ b = d) ↔
    (∀ t u, Active m t → Active m u → (m:Int)*m ∣ t-u) := by
  constructor
  · intro h t u ht hu
    obtain ⟨rt,a,b,st⟩ := (active_iff hm t).mp ht
    obtain ⟨ru,c,d,su⟩ := (active_iff hm u).mp hu
    exact (same_slope_iff rt st ru su).mpr (h a b c d (of_root rt st) (of_root ru su))
  · intro h a b c d x y
    obtain ⟨t,rt,st⟩ := to_root hm x
    obtain ⟨u,ru,su⟩ := to_root hm y
    exact (same_slope_iff rt st ru su).mp (h t u
      ((active_iff hm t).mpr ⟨rt,a,b,st⟩) ((active_iff hm u).mpr ⟨ru,c,d,su⟩))

end Markov
