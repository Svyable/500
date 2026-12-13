module

public import Balance

@[expose] public section

/-! Simultaneous reduction. At the first length violating an exponential
upper bound, deleting any binary four-block gives a smaller length. The
projection rank estimate and the window argument remove few enough vertices
to keep this information on the induced subcode. -/
set_option autoImplicit false
namespace Contact399
open Finset ProofAtlas500.Trifference
open scoped Classical

variable {n a b K : ℕ}

/-- Binary restrictions can be punctured without collisions once the
restricted family contains at least three words. -/
theorem shorten {C : Finset (W n)} (hc : Contact399.Trifferent C)
    (f : Fin 4 → Fin n) (hf : Function.Injective f) (q : W 4) :
    ∃ d, n = d + 4 ∧ ∃ U : Finset (W d), Contact399.Trifferent U ∧
      ((blockBox C f q).card ≤ 2 ∨ (blockBox C f q).card = U.card) := by
  let I := univ.image f
  let J := Iᶜ
  have sz : I.card = 4 := by simp [I,card_image_of_injective _ hf]
  have kn : 4 ≤ n := by simpa [sz] using I.card_le_univ
  have eq : n = J.card + 4 := by simp [J,card_compl,sz,Nat.sub_add_cancel kn]
  let D := blockBox C f q
  let g : W n → W J.card := fun x i => x ((equivFin J).symm i)
  have sep (x : W n) (hx : x ∈ D) (y : W n) (hy : y ∈ D) (z : W n) (hz : z ∈ D)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ i, Rainbow (g x i) (g y i) (g z i) := by
    obtain ⟨mx,ax⟩ := mem_filter.mp hx
    obtain ⟨my,ay⟩ := mem_filter.mp hy
    obtain ⟨mz,az⟩ := mem_filter.mp hz
    obtain ⟨i,r⟩ := hc x mx y my z mz xy xz yz
    have hi : i ∈ J := by
      apply mem_compl.mpr
      intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact three _ _ _ _ (ax j) (ay j) (az j) r
    exact ⟨equivFin J ⟨i,hi⟩,by simpa [g] using r⟩
  refine ⟨J.card,eq,D.image g,?_,?_⟩
  · intro x hx y hy z hz xy xz yz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact sep u hu v hv w hw (mt (congrArg g) xy) (mt (congrArg g) xz) (mt (congrArg g) yz)
  · by_cases e : D.card ≤ 2
    · exact Or.inl e
    right
    symm
    apply card_image_iff.mpr
    intro x hx y hy h
    by_contra ne
    obtain ⟨z,hz,zy⟩ := exists_mem_ne (s := D.erase x) (by
      rw [card_erase_of_mem (show x ∈ D from hx)]; omega) y
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨i,r⟩ := sep x hx y hy z hz ne zx.symm zy.symm
    exact r.1 (congrFun h i)

def Regular (n : ℕ) (C : Finset (W n)) : Prop :=
  far n C ∧ Balanced C ∧
  ∀ x ∈ C, density C * (2:ℚ)^n ≤ 100000 * ∑ y ∈ C, edge x y

theorem trim {D : Finset (W n)} (hd : Contact399.Trifferent D)
    (ab : 299997*b ≤ 200000*a) :
    ∃ B ⊆ D, Contact399.Trifferent B ∧
      (∀ x ∈ B, density B * (2:ℚ)^n ≤ 100000 * ∑ y ∈ B, edge x y) ∧
      99998 * D.card * b^n ≤ 100000 * B.card * b^n + 700000 * a^n := by
  obtain ⟨B,R,hb,hr,cnt,deg,bd⟩ := peel D (density D * 2^n / 100000)
  have sub {E : Finset (W n)} (h : E ⊆ D) : Contact399.Trifferent E :=
    fun x hx y hy z hz => hd x (h hx) y (h hy) z (h hz)
  refine ⟨B,hb,sub hb,?_,?_⟩
  · intro x hx
    have le : density B ≤ density D := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card hb) (pow_nonneg (by norm_num) _)
    exact (mul_le_mul_of_nonneg_right le (pow_nonneg (by norm_num) _)).trans
      (by linarith only [deg x hx])
  have loss : 100000 * density R ≤ 2 * density D + 700000 * rho^n := by
    by_cases empty : R.card = 0
    · have h := (density_bounds hd).1
      have r := pow_nonneg (by unfold rho; norm_num : 0 ≤ rho) n
      rw [show density R = 0 by simp [density,empty]]
      linarith
    have pos : 0 < (R.card:ℚ) * 2^n :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero empty) (pow_pos (by norm_num) _)
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [localization (sub hr),bd]
  have e := mul_le_mul_of_nonneg_right loss
    (pow_nonneg (by have := Nat.cast_nonneg (α := ℚ) b; linarith : 0 ≤ 3*(b:ℚ)/2) n)
  have scale : rho * (3*(b:ℚ)/2) ≤ a := by
    have c : 299997 * (b:ℚ) ≤ 200000 * (a:ℚ) := by exact_mod_cast ab
    unfold rho
    linarith
  have l : 100000 * R.card * b^n ≤ 2 * D.card * b^n + 700000*a^n := by
    unfold density at e
    rw [add_mul,← mul_assoc (100000:ℚ),← mul_assoc (2:ℚ) (D.card:ℚ),
      mul_assoc (100000*_),mul_assoc (2 * (D.card:ℚ)),mul_assoc (700000:ℚ),
      ← mul_pow,← mul_pow,show (2/3:ℚ) * (3*(b:ℚ)/2) = b by ring] at e
    have t := pow_le_pow_left₀
      (by unfold rho; have := Nat.cast_nonneg (α := ℚ) b; linarith : 0 ≤ rho * (3*(b:ℚ)/2)) scale n
    have k : 100000 * (R.card:ℚ) * (b:ℚ)^n ≤ 2 * (D.card:ℚ) * (b:ℚ)^n + 700000*(a:ℚ)^n := by
      linarith only [t,e]
    exact_mod_cast k
  have e' := congrArg (fun x => x * b^n) cnt
  simp only [add_mul] at e'
  simp only [mul_assoc] at l ⊢
  omega

theorem propagate {d X Y : ℕ} (ab : 299997*b ≤ 200000*a) (ha : 0 < a) (hb : 0 < b)
    (short : X * b^d ≤ K * a^d) (big : 99996*K*a^(d+4) ≤ 100000*Y*b^(d+4)) :
    100000*X ≤ 19755*Y := by
  have power := Nat.pow_le_pow_left ab 4
  rw [mul_pow,mul_pow] at power
  have e : 100000^2 * b^4 ≤ 19755 * 99996 * a^4 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 299997) (n := 4))
    calc
      _ = 100000^2 * (299997^4 * b^4) := by ring
      _ ≤ 100000^2 * (200000^4 * a^4) := Nat.mul_le_mul_left _ power
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 100000)
      (Nat.pow_pos hb (n := d+4))) (Nat.pow_pos ha (n := 4)))
  calc
    _ = (X*b^d) * (100000^2*b^4) * a^4 := by rw [pow_add]; ring
    _ ≤ (K*a^d) * (19755*99996*a^4) * a^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul short e)
    _ = 19755 * (99996*K*a^(d+4)) * a^4 := by rw [pow_add]; ring
    _ ≤ 19755 * (100000*Y*b^(d+4)) * a^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
    _ = _ := by ring

theorem first_failure {C : Finset (W n)} (hc : Contact399.Trifferent C)
    (ab : 299997*b ≤ 200000*a) (hb : 0 < b) (hk : 1000000 ≤ K)
    (large : K*a^n < C.card*b^n)
    (prior : ∀ d < n, ∀ U : Finset (W d), Contact399.Trifferent U → U.card*b^d ≤ K*a^d) :
    ∃ B ⊆ C, Contact399.Trifferent B ∧ Regular n B ∧ 99996*K*a^n ≤ 100000*B.card*b^n := by
  have ba : b ≤ a := by omega
  have ha : 0 < a := by omega
  obtain ⟨D,dc,hd,farD,sz⟩ := expurgate hc (7*n/50)
  have ev : (ball n (7*n/50)).card * b^n ≤ a^n := by
    have bv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
      entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4000) (n := n))
    rw [← mul_assoc, mul_comm (4000^n), ← mul_pow 4000]
    apply (Nat.mul_le_mul_right _ bv).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) n
  obtain ⟨B,bd,ht,deg,loss⟩ := trim hd ab
  have big : 99996*K*a^n ≤ 100000*B.card*b^n := by
    have s := Nat.mul_le_mul_right (b^n) sz
    rw [add_mul] at s
    have k := Nat.mul_le_mul_right (a^n) hk
    simp only [mul_assoc] at loss ⊢
    omega
  refine ⟨B,bd.trans dc,ht,⟨fun x hx y hy => farD x (bd hx) y (bd hy),balance B ?_,deg⟩,big⟩
  intro f hf q
  obtain ⟨d,eq,U,hu,cases⟩ := shorten ht f hf q
  have short : (blockBox B f q).card * b^d ≤ K*a^d := by
    rcases cases with small|same
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ba _)
    · rw [same]
      exact prior d (by omega) U hu
  exact propagate ab ha hb short (by rw [← eq]; exact big)

/-- The same exponential base transfers, up to a uniform leading constant. -/
theorem regular_iff (hb : 0 < b) (ab : 299997*b ≤ 200000*a) :
    Bound free a b ↔ Bound Regular a b := by
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨c,N,h⟩
  let K := 1000000 + 2*c + 3^N
  refine ⟨K,0,?_⟩
  intro n _
  induction n using Nat.strong_induction_on with
  | _ n prior =>
    intro C hc _
    have ba : b ≤ a := by omega
    by_cases hN : n < N
    · have cp : C.card ≤ 3^n := by simpa [Word,Fintype.card_fun] using C.card_le_univ
      have ck : C.card ≤ K :=
        (cp.trans (Nat.pow_le_pow_right (by decide : 0 < 3) hN.le)).trans (by unfold K; omega)
      exact Nat.mul_le_mul ck (Nat.pow_le_pow_left ba _)
    by_contra! large
    have hk : 1000000 ≤ K := by unfold K; generalize 3^N = u; omega
    obtain ⟨B,_,good,reg,big⟩ := first_failure hc ab hb hk large
      (fun d e U hu => prior d e (Nat.zero_le _) U hu trivial)
    have top := h n (by omega) B good reg
    have lt := Nat.mul_lt_mul_of_pos_right
      (show 100000*c < 99996*K by unfold K; generalize 3^N = u; omega)
      (Nat.pow_pos (show 0 < a by omega) (n := n))
    rw [mul_assoc 100000] at lt
    rw [mul_assoc 100000] at big
    exact (not_lt.mpr (big.trans (Nat.mul_le_mul_left _ top))) lt

theorem regular_strict : BeatsElias free ↔ BeatsElias Regular := by
  constructor
  · rintro ⟨a,b,hb,hs,c,N,h⟩
    exact ⟨a,b,hb,hs,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨a,b,hb,hs,bd⟩
  by_cases e : 299997*b ≤ 200000*a
  · exact ⟨a,b,hb,hs,(regular_iff hb e).mpr bd⟩
  refine ⟨299997,200000,by decide,by decide,(regular_iff (by decide) (by decide)).mpr ?_⟩
  obtain ⟨c,N,h⟩ := bd
  refine ⟨c,N,fun n hn C hc hh => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
  rw [mul_right_comm,mul_assoc c,← mul_pow]
  apply (Nat.mul_le_mul_right _ (h n hn C hc hh)).trans
  rw [mul_assoc,← mul_pow,mul_comm a 200000]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Contact399
