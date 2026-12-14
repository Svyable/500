import Split
import Quadratic

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1000000

theorem corner_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    {x y j k : D} (ne1 : ratio B Y x y j k ≠ 1) (ne2 : ratio B Y x y j k ≠ -1) :
    (p+1)^2 ≤ 4*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  let Good := fun x y i t : D => ratio B Y x y i t = 1 ∨ ratio B Y x y i t = -1
  have transSlots (x y : D) : ∀ i t l, Good x y i t → Good x y t l → Good x y i l := by
    intro i t l u v
    have rel : ratio B Y x y i t * ratio B Y x y t l = ratio B Y x y i l := by
      calc
        _ = (B x t * Y t x) * (B y t * Y t y) * ratio B Y x y i l := by unfold ratio; ring
        _ = _ := by rw [flat,flat,one_mul,one_mul]
    unfold Good at u v ⊢
    rcases u with u|u <;> rcases v with v|v <;> rw [u,v] at rel <;> grind
  have combine (u v z i t : D) (e : Good u z i t) (f : Good v z i t) : Good u v i t := by
    have eq := ratio_mul B Y flat u z v i t
    have inv : ratio B Y v z i t * ratio B Y z v i t = 1 := by
      rw [ratio_mul B Y flat,ratio,flat,flat,one_mul]
    unfold Good at e f ⊢
    rcases e with e|e <;> rcases f with f|f <;> rw [e] at eq <;> rw [f] at inv <;> grind
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let I := fun (u i : D) => S.image (fun r => (r i,r.symm u))
  have force (u i z l : D) (miss : (z,l) ∉ I u i) : Good u z i l := by
    by_cases uz : u = z
    · subst z; left; rw [ratio,flat,flat,one_mul]
    by_cases il : i = l
    · subst l; exact Or.inl (unit_ratio _ _ flat _ _ _)
    have zero := blank_two (x := u) (y := z) ab (Ne.symm il) nb by' (fun r hr e f => miss
      (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,Prod.ext f (r.symm_apply_eq.mpr e.symm)⟩))
    have v := two_slots h ab (Ne.symm il) uz by'
    dsimp only at v
    rw [zero,coef,flat,flat,flat,flat] at v
    have two := odd_ne K h
    have nonzero := mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ nonzero
    linear_combination -v
  have cover : (univ : Finset (D × D)) ⊆ I x j ∪ I y j ∪ (I x k ∪ I y k) := by
    rintro ⟨z,l⟩ _
    by_contra bad
    simp only [mem_union,not_or] at bad
    have f := combine x y z j l (force x j z l bad.1.1) (force y j z l bad.1.2)
    have g := combine y x z k l (force y k z l bad.2.2) (force x k z l bad.2.1)
    have g' : Good x y l k := by
      unfold Good at *
      rw [show ratio B Y x y l k = ratio B Y y x k l by unfold ratio; ring]
      exact g
    exact (transSlots x y j l k f g').elim ne1 ne2
  have pair (i : D) : (I x i ∪ I y i).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (pair j) (pair k)))
  rw [card_univ,Fintype.card_prod,Fintype.card_option,ZMod.card] at bound
  change (p+1)^2 ≤ 4*S.card
  rw [pow_two]
  omega

theorem flat_square_scores (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    (p+1)^2 ≤ 4*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  have odd : 2 < p := by omega
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · by_cases sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1
    · have c := cubic_scores (by omega) ab nb by' flat sign coef
      have c3 : (p+1)^2*4 ≤ (p+1)^3 := by
        rw [pow_succ (p+1) 2]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    push Not at sign
    obtain ⟨x,y,j,k,n1,n2⟩ := sign
    exact corner_scores odd ab nb by' flat coef n1 n2
  have bal (x : D) : B x a * Y a x + B x b * Y b x = 2 := by rw [flat,flat,one_add_one_eq_two]
  have c := balanced_pair_scores odd ab nb by' bal coef
  nlinarith

theorem flat_square_veto (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : 4*ban.card < (p+1)^2) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  apply veto_from_score_bound (by omega) ab A B ha ban
  have := flat_square_scores h ab ne inv flat
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.corner_scores
#print axioms PrimeRota.Two.flat_square_scores
#print axioms PrimeRota.Two.flat_square_veto

namespace PrimeRota.Sparse
open scoped Classical
open Finset
private lemma quantitative (n t q m : ℕ) (tn : t ≤ n)
    (e : n*n ≤ m + t + (n-t)*(n-t) + 2*q*(t-q)) (qt : q ≤ t) :
    n*t ≤ 2*m+2*t := by
  have u : 2*q*(t-q) + 2*q*(t-q) ≤ t*t := by
    have eq := Nat.add_sub_of_le qt
    have le : 2*q*(t-q) ≤ q*q+(t-q)*(t-q) := by
      suffices ∀ a b : ℕ, a ≤ b → 2*a*b ≤ a*a+b*b by
        rcases le_total q (t-q) with l | l
        · exact this _ _ l
        · nlinarith only [this _ _ l]
      intro a b h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    nlinarith only [le,congrArg (fun a : ℕ => a*a) eq]
  have v : 2*n*n ≤ 2*m + 2*t + 2*(n-t)*(n-t) + t*t := by
    nlinarith only [e,u]
  have eq := Nat.add_sub_of_le tn
  have l := Nat.mul_le_mul_left t tn
  have q1 := congrArg (fun a : ℕ => a*a) eq
  have q2 := congrArg (fun a : ℕ => a*t) eq
  nlinarith only [v,l,q1,q2]

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma price (two : (2:K) ≠ 0)
    (E : I → K) (S : Finset (I × I))
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 → (x,y) ∈ S) :
    let t := (univ.filter fun x => E x ≠ 0).card
    Fintype.card I*t ≤ 2*S.card+2*t := by
  classical
  let T := univ.filter fun x => E x ≠ 0
  let Z := univ.filter fun x => E x = 0
  let n := Fintype.card I
  have tn : T.card ≤ n := by simpa [n] using T.card_le_univ
  have zn : Z.card = n - T.card := by
    have v : Z.card + T.card = n := by
      simpa only [card_univ] using (card_filter_add_card_filter_not
        (s := (univ : Finset I)) (fun x => E x = 0))
    omega
  change n*T.card ≤ 2*S.card + 2*T.card
  by_cases bad : T.card = 0
  · simp [bad]
  let A := fun x => univ.filter fun y => E y = E x
  obtain ⟨x,hx,maxi⟩ := exists_max_image T (fun x => (A x).card)
    (card_pos.mp (by omega))
  have nx := (mem_filter.mp hx).2
  have ax : A x ⊆ T := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hy).2]; exact nx⟩
  let R := T \ A x
  have cr : R.card = T.card - (A x).card := card_sdiff_of_subset ax
  have subset : (univ : Finset (I × I)) ⊆
      S ∪ T.diag ∪ (Z ×ˢ Z) ∪ ((A x) ×ˢ R) ∪
      R.biUnion (fun y => ({y} : Finset I) ×ˢ (univ.filter fun z => E z = - E y)) := by
    rintro ⟨y,z⟩ _
    by_cases h : (y,z) ∈ S
    · simp [h]
    by_cases yz : y = z
    · subst z
      by_cases hy : E y = 0 <;> simp [T,Z,hy]
    have ez : E z = -E y := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact of_not_not (fun t => h (cover y z yz t)))
    by_cases hy : E y = 0
    · simp [Z,hy,ez]
    by_cases e : E y = E x
    · have nz : E z ≠ E x := by
        intro z'
        apply two
        exact (mul_eq_zero.mp (show (2:K)*E x = 0 by rw [two_mul]; grind)).resolve_right nx
      simp [A,R,T,e,nx,nz,show E z ≠ 0 by rw [ez]; exact neg_ne_zero.mpr hy]
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨y,by simp [R,T,A,e,hy],by simp [ez]⟩
  have lim : (R.biUnion (fun y => ({y} : Finset I) ×ˢ
      (univ.filter fun z => E z = - E y))).card ≤ R.card * (A x).card := by
    refine card_biUnion_le.trans ?_
    rw [← sum_const_nat (s := R) (f := fun _ => (A x).card) (m := (A x).card)
      (fun _ _ => rfl)]
    refine sum_le_sum fun y hy => ?_
    rw [card_product,card_singleton,one_mul]
    have ny := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_cases ex : ∃ z, E z = -E y
    · obtain ⟨z,hz⟩ := ex
      rw [← hz]
      exact maxi z (by simp [T,hz,ny])
    · push Not at ex
      simp [ex]
  have count := card_le_card subset
  have un (a b : Finset (I × I)) := card_union_le a b
  have flat (a b c d e : Finset (I × I)) :
      (a ∪ b ∪ c ∪ d ∪ e).card ≤ a.card+b.card+c.card+d.card+e.card := by
    have := un a b
    have := un (a ∪ b) c
    have := un (a ∪ b ∪ c) d
    have := un (a ∪ b ∪ c ∪ d) e
    omega
  have val := count.trans (flat _ _ _ _ _)
  simp only [card_univ,Fintype.card_prod,diag_card,card_product,zn,cr] at val
  rw [cr] at lim
  have goal : n*n ≤ S.card + T.card + (n-T.card)*(n-T.card) +
      2*(A x).card*(T.card-(A x).card) := by
    unfold n at *
    nlinarith only [val,lim]
  exact quantitative n T.card (A x).card S.card tn goal (card_le_card ax)
end PrimeRota.Sparse

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

noncomputable def defects (a b i j : D) (B Y : Matrix D D K) :=
  (univ.filter fun x => (W a b a b b a : K) - 2*(M a b a b : K) +
    2*(M a b a b : K)*(B x i * Y i x + B x j * Y j x) ≠ 0).card

theorem defect_bound (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    (p-1)*defects a b i j B Y ≤ 4*(univ.filter fun u : Perm D =>
      placed (couple a b 1 B u) ≠ 0).card := by
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let L := S.image fun u => (u i,u j)
  let R := S.image fun u => (u j,u i)
  let E := fun x => (W a b a b b a : K) - 2*(M a b a b : K) +
    2*(M a b a b : K)*(B x i * Y i x + B x j * Y j x)
  have cov (x y : D) (xy : x ≠ y) (ne : E x + E y ≠ 0) : (x,y) ∈ L ∪ R := by
    by_contra bad
    have z := empty_pair h ab ij xy by'
      (blank_two ab ij nb by' (fun r hr e f => bad
        (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
      (blank_two ab ij nb by' (fun r hr e f => bad
        (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
    apply ne
    unfold E
    linear_combination 2*z
  have bound := Sparse.price (odd_ne K h) E (L ∪ R) cov
  let t := defects a b i j B Y
  change Fintype.card D*t ≤ 2*(L ∪ R).card+2*t at bound
  change (p-1)*t ≤ 4*S.card
  have lc : L.card ≤ S.card := card_image_le
  have rc : R.card ≤ S.card := card_image_le
  have uc := card_union_le L R
  rw [show Fintype.card D = p-1+2 by simp [ZMod.card]; omega,add_mul] at bound
  omega
end PrimeRota.Two
#print axioms PrimeRota.Two.defect_bound

namespace PrimeRota.Six
open Finset
variable {K : Type*} [Field K] [CharP K 5]
local notation "I" => Fin 5
def q (a b : K) := a * b⁻¹ + a⁻¹ * b
def h (a : K) := a - a⁻¹

/-- A difference of two symmetric rank-two forms cannot be a nonzero
constant off the diagonal and zero on it in characteristic five. -/
theorem offdiag (a b : I → K) (c : K)
    (eq : ∀ i j, q (a i) (a j) - q (b i) (b j) = if i = j then 0 else c) :
    c = 0 := by
  by_contra ne
  let v := fun i : I => (![a i,(a i)⁻¹,b i,(b i)⁻¹] : Fin 4 → K)
  have li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have atcol (l : Fin 4) : ∑ i, w i * v i l = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hw l
    have same (j : I) : w j = ∑ i, w i := by
      have z : ∑ i, w i * (q (a i) (a j) - q (b i) (b j)) = 0 := by
        calc
          _ = ∑ i, (w i * v i 0 * (a j)⁻¹ + w i * v i 1 * a j -
              (w i * v i 2 * (b j)⁻¹ + w i * v i 3 * b j)) := by
            apply sum_congr rfl
            intro i _
            simp [v,q,mul_add,mul_sub,mul_assoc]
          _ = 0 := by
            rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
              ← sum_mul,← sum_mul,atcol,atcol,atcol,atcol]
            ring
      have f (i : I) : w i * (q (a i) (a j) - q (b i) (b j)) =
          w i * c - (if i = j then w i * c else 0) := by
        rw [eq]; split <;> simp
      simp only [f,sum_sub_distrib,← sum_mul,sum_ite_eq',mem_univ,↓reduceIte] at z
      exact (mul_right_cancel₀ ne (sub_eq_zero.mp z)).symm
    intro j
    have t : (∑ i, w i) = ∑ _i : I, (∑ i, w i) := sum_congr rfl (fun i _ => same i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,CharP.cast_eq_zero K 5,zero_mul] at t
    exact (same j).trans t
  have bad := li.fintype_card_le_finrank
  simp at bad

theorem core_impossible (C : I → I → K) (nz : ∀ x j, C x j ≠ 0)
    (col : ∀ j, ∑ x, C x j = -1) (inv : ∀ j, ∑ x, (C x j)⁻¹ = 1)
    (mask : ∀ x z j k, x ≠ z → j ≠ k →
      h (C x j) + q (C x j) (C x k) = h (C z j) + q (C z j) (C z k)) : False := by
  have same (x z : I) : h (C x 0) = h (C z 0) := by
    by_cases e : x = z
    · rw [e]
    apply sub_eq_zero.mp
    apply offdiag (C z) (C x)
    intro i j
    split
    · rename_i ij
      subst j
      simp [q,nz]
    rename_i ij
    have v := mask x z i j e ij
    by_cases iz : i = 0
    · subst i; linear_combination -v
    have u := mask x z i 0 e iz
    have t := mask x z 0 i e (Ne.symm iz)
    unfold q at v u t ⊢
    linear_combination -v + u - t
  have sum : ∑ x, h (C x 0) = 0 := by
    rw [sum_congr rfl (fun i _ => same i 0),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,CharP.cast_eq_zero K 5,zero_mul]
  unfold h at sum
  rw [sum_sub_distrib,col,inv] at sum
  have ne : (2:K) ≠ 0 := by
    have t : ¬ 5 ∣ 2 := by decide
    simpa using (mt (CharP.cast_eq_zero_iff K 5 2).mp t)
  apply ne
  linear_combination -sum

end PrimeRota.Six
#print axioms PrimeRota.Six.core_impossible

namespace PrimeRota.Six
open Finset
variable {K : Type*} [Field K] [CharP K 5]

/-- A nonzero constant difference of two position marginals requires
at least four permutations. Each occurrence costs one, with a bonus
if its signed weight alone could realize the target. -/
theorem four_needed {J : Type} (S : Finset J)
    (u v : J → Fin 5) (w : J → K) (c : K) (ne : c ≠ 0)
    (diff : ∀ y, (∑ r ∈ S with u r = y, w r) - (∑ r ∈ S with v r = y, w r) = c) :
    4 ≤ S.card := by
  classical
  let cost := fun (y : Fin 5) (r : J) =>
    (if u r = y then (if w r = c then 2 else 1 : ℕ) else 0) +
    (if v r = y then (if -w r = c then 2 else 1 : ℕ) else 0)
  have low (y : Fin 5) : 2 ≤ ∑ r ∈ S, cost y r := by
    let L := S.filter fun r => u r = y
    let R := S.filter fun r => v r = y
    have eq : (∑ r ∈ L, w r) - (∑ r ∈ R, w r) = c := diff y
    unfold cost
    rw [sum_add_distrib,← sum_filter,← sum_filter]
    have aux (T : Finset J) (f : J → K) :
        T.card ≤ ∑ r ∈ T, (if f r = c then 2 else 1 : ℕ) := by
      simpa using (sum_le_sum (s := T) (f := fun _ => (1:ℕ))
        (g := fun r => if f r = c then 2 else 1) (by intro r _; split <;> omega))
    have l := aux L w
    have r := aux R (fun i => -w i)
    by_cases big : 2 ≤ L.card + R.card
    · exact big.trans (Nat.add_le_add l r)
    change 2 ≤ (∑ i ∈ L, (if w i = c then 2 else 1 : ℕ)) +
      ∑ i ∈ R, (if -w i = c then 2 else 1 : ℕ)
    by_cases e : L.card = 0
    · rw [card_eq_zero.mp e,sum_empty,zero_sub] at eq
      have rc : R.card = 1 := by
        by_contra bad
        rw [card_eq_zero.mp (show R.card = 0 by omega),sum_empty,neg_zero] at eq
        exact ne eq.symm
      obtain ⟨a,ha⟩ := card_eq_one.mp rc
      rw [ha,sum_singleton] at eq
      simp [card_eq_zero.mp e,ha,eq]
    obtain ⟨a,ha⟩ := card_eq_one.mp (show L.card = 1 by omega)
    have z := card_eq_zero.mp (show R.card = 0 by omega)
    rw [ha,z,sum_singleton,sum_empty,sub_zero] at eq
    simp [ha,z,eq]
  have high (r : J) (_ : r ∈ S) : (∑ y, cost y r) ≤ 3 := by
    have two : (2:K) ≠ 0 := by
      have t : ¬ 5 ∣ 2 := by decide
      simpa using (mt (CharP.cast_eq_zero_iff K 5 2).mp t)
    have n : -c ≠ c := by
      intro e
      apply mul_ne_zero two ne
      rw [two_mul]; exact (congrArg (fun x => x + c) e.symm).trans (neg_add_cancel c)
    simp only [cost,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    by_cases h : w r = c
    · simp [h,n]
    by_cases g : -w r = c <;> simp [g,h]
  have le := sum_le_sum (s := univ) (fun y _ => low y)
  rw [sum_comm] at le
  have b := le.trans (sum_le_sum high)
  simp at b
  omega
end PrimeRota.Six
#print axioms PrimeRota.Six.four_needed
