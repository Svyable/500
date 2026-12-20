import Cross

namespace Markov

/-- One orientation for each odd prime power. False selects bc-ad. -/
def Oriented (q a b c d : Int) (flip : Bool) : Prop :=
  q ∣ if flip then b*d-a*c else b*c-a*d

theorem orientation {a b c d m p n : Nat}
    (left : Triple a b m) (right : Triple c d m)
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (pm : p^n ∣ m) :
    ∃ i, Oriented (p^(n+n) : Nat) a b c d i := by
  obtain ⟨ha,hab,bm,he⟩ := left
  obtain ⟨hc,hcd,dm,hf⟩ := right
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y
  have pd : (p:Int) ∣ (m:Int) := Int.ofNat_dvd.mpr
    (Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn)) pm)
  have pa := (units (by omega) (by omega) (by omega) x hp pd).1
  have pc := (units (by omega) (by omega) (by omega) y hp pd).1
  rcases crossed x y hp hp2 hn (Int.ofNat_dvd.mpr pm) pa pc with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- A positive linear form evaluated at a point in the box cannot reach M. -/
theorem separate_box {u v c d C D M : Int} (hc : 0 < c) (hd : 0 < d)
    (bc : c ≤ C) (bd : d ≤ D) (hu : 0 < u) (hv : 0 < v)
    (short : u*C+v*D < M) (div : M ∣ u*c+v*d) : False := by
  have := Int.mul_pos hu hc
  have := Int.mul_pos hv hd
  have := Int.le_of_dvd (by omega) div
  have := Int.mul_le_mul_of_nonneg_left bc (Int.le_of_lt hu)
  have := Int.mul_le_mul_of_nonneg_left bd (Int.le_of_lt hv)
  omega

theorem merge_moduli {p q : Nat} {x : Int} (co : p.Coprime q)
    (l : (p:Int) ∣ x) (r : (q:Int) ∣ x) : (↑(p*q) : Int) ∣ x := by
  rw [← Int.natAbs_dvd_natAbs] at l r ⊢
  exact co.mul_dvd_of_dvd_of_dvd l r

/-- Coefficient test for the anchor (1,b,m). -/
def Fits (q b u v : Int) (i : Bool) : Prop :=
  q ∣ if i then v+b*u else u+b*v

instance (q b u v : Int) (i : Bool) : Decidable (Fits q b u v i) := by
  unfold Fits
  infer_instance

theorem lift_form {q b u v c d : Int} {i : Bool}
    (h : Oriented q 1 b c d i) (fit : Fits q b u v i) : q ∣ u*c+v*d := by
  cases i <;> simp [Oriented, Fits] at h fit
  · rw [show u*c+v*d = (u+b*v)*c-v*(b*c-d) by grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left fit) (Int.dvd_mul_of_dvd_right h)
  · rw [show u*c+v*d = (v+b*u)*d-u*(b*d-c) by grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left fit) (Int.dvd_mul_of_dvd_right h)

private def weights : Bool → Bool → Bool → Int × Int
  | false,false,false => (18756,128557)
  | false,false,true  => (282905,31159)
  | false,true,false  => (713699,8503)
  | false,true,true   => (1607188,3177)
  | true,false,false  => (1026207,3545)
  | true,false,true   => (1027085,1053)
  | true,true,false   => (886689,2521)
  | true,true,true    => (128557,18756)

private theorem verified : ∀ i j k : Bool,
    let (u,v) := weights i j k
    0 < u ∧ 0 < v ∧ u*313+v*49104 < 9645007681 ∧
    Fits 289 75025 u v i ∧ Fits 2809 75025 u v j ∧ Fits 11881 75025 u v k := by
  decide +kernel

theorem no_signed_box {c d : Int} {i j k : Bool}
    (hc : 0 < c) (hd : 0 < d) (bc : c ≤ 313) (bd : d ≤ 49104)
    (x : Oriented 289 1 75025 c d i)
    (y : Oriented 2809 1 75025 c d j)
    (z : Oriented 11881 1 75025 c d k) : False := by
  have h := verified i j k
  dsimp only at h
  obtain ⟨hu,hv,small,f,g,l⟩ := h
  apply separate_box hc hd bc bd hu hv small
  have xy := merge_moduli (p := 289) (q := 2809)
    (by rw [Nat.coprime_iff_gcd_eq_one]; decide) (lift_form x f) (lift_form y g)
  exact merge_moduli (p := 289*2809) (q := 11881)
    (by rw [Nat.coprime_iff_gcd_eq_one]; decide) xy (lift_form z l)

theorem resolve196418 (anchor : Triple 1 75025 196418)
    (p : Prime 17) (q : Prime 53) (r : Prime 109)
    {c d : Nat} (h : Triple c d 196418) : c = 1 ∧ d = 75025 := by
  by_cases e : c = 1
  · subst c; exact ⟨rfl, sameLeft h anchor⟩
  obtain ⟨i,x⟩ := orientation (n := 1) anchor h p (by decide) (by decide) (by decide)
  obtain ⟨j,y⟩ := orientation (n := 1) anchor h q (by decide) (by decide) (by decide)
  obtain ⟨k,z⟩ := orientation (n := 1) anchor h r (by decide) (by decide) (by decide)
  obtain ⟨hc,cd,dm,he⟩ := h
  have eq := congrArg Int.ofNat he
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at eq
  have cap := half (by decide) (by omega) (by omega) (by omega) eq
  have bd := Int.mul_le_mul_of_nonneg_right (show 2 ≤ (c:Int) by omega) (show 0 ≤ (d:Int) by omega)
  have bc : (c:Int) ≤ 313 := by
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_le_mul (show 314 ≤ (c:Int) by omega) (show 314 ≤ (d:Int) by omega)
      (by omega) (by omega)
    omega
  exact False.elim (no_signed_box (c := c) (d := d) (by omega) (by omega) bc (by omega) x y z)

end Markov
