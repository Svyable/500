module
public import New617.Deficit

/-!
# One fifth of the normalized shortfall on two pivots

For r ≥ 10000 the sum of two distinct normalized row deficits exceeds 1/5.
This improves the 4/25 estimate in Sneiderman's StrongPair module.
Count a bounded subset of the marked outsiders. The floor on all other
filled rows forces assignments to the largest-deficit row.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Davis617 CaseA
namespace Row617.Exchange.Fifth

set_option maxHeartbeats 2000000
variable {r m n d p A F x : ℕ}

private def Cap (r p d J : ℕ) :=
  2*(r-1)*(J+1) > 2*(r-1)*d + 2*p*(J+1)+(J+1)*J

private def Outside (r m p F x : ℕ) :=
  2*((r:ℝ)-1)*(m-(x:ℝ)+1) ≤ (2*(p:ℝ)+F)*(r-(x:ℝ))

private def Room (r d p A x : ℕ) :=
  3*p+2*A+2*x+2 ≤ r+d ∧
  2*(r:ℝ)*d < 2*((p:ℝ)+A)*(r-2-3*(p:ℝ)-2*A+d) +
    2*(r-2-3*(p:ℝ)-2*A)*x-(x:ℝ)^2

private def Scheme (r m n : ℕ) : Prop :=
  ∃ p A F : ℕ, r+m*n < p*p ∧ F ≤ A ∧ Cap r p m A ∧ Cap r p n F ∧
    (∀ d x : ℕ, d ≤ n → x ≤ F → Room r d p A x) ∧
    (∀ x : ℕ, x ≤ A → Outside r m p F x → Room r m p A x)

/-- The band endpoints l,u and coefficients w,a,b,c,q use ten-thousandths.
The lower bound z for the normalized number of assigned outsiders in the
largest-deficit row uses millionths. -/
private def Checks (l u w a b c q z : ℕ) : Prop :=
  l ≤ 2000 ∧ b ≤ a ∧ a ≤ 10000 ∧ q ≤ 10000 ∧
  u*(2000-l)+10000 < w*w ∧
  (2*(w+1)+a)*(a+1) < 2*9999*(a-u) ∧
  (2*(w+1)+b)*(b+1) < 2*9999*(b-(2000-l)) ∧
  c+3*(w+1)+2*a+2 = 10000 ∧ q+1 = w+a ∧
  a ≤ c ∧ 2*b ≤ c ∧ 2*a ≤ c+l ∧
  2*(w+1)+b < 19998 ∧
  (z=0 ∨ (19998-(2*(w+1)+b))*z + 1000000*(2*(w+1)+b) ≤ 1999800*l) ∧
  10000*q*(c+(2000-l)) > 100000000*(2000-l) ∧
  20000*q*(c+u)+200*c*z > 200000000*u+z*z

private lemma cap {w a u : ℕ}
    (hr : 10000 ≤ r) (hi : 10000*m ≤ u*r) (ps : 10000*p ≤ (w+1)*r)
    (lA : 10000*A ≤ a*r) (lo : a*r ≤ 10000*(A+1)) (sz : 10000*(A+1) ≤ (a+1)*r)
    (test : (2*(w+1)+a)*(a+1) < 2*9999*(a-u)) :
    Cap r p m A := by
  have ua : u ≤ a := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at test
    omega
  have fee : 10000*(2*p+A) ≤ (2*(w+1)+a)*r := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have := lA
    omega
  have paid : 10000*m+(a-u)*r ≤ 10000*(A+1) := by
    have := Nat.mul_le_mul_right r ua
    rw [Nat.sub_mul]
    omega
  have lower : 9999*r ≤ 10000*(r-1) := by omega
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  unfold Cap
  linarith only [Nat.mul_le_mul fee sz, Nat.mul_le_mul_left (r-1) paid,
    Nat.mul_le_mul_left ((a-u)*r) lower, Nat.mul_lt_mul_of_pos_right test pos]

private lemma clear {u c q z : ℕ} (hr : 10000 ≤ r)
    (pc : c*r+3*(10000*p)+2*(10000*A)+2*10000 ≤ 10000*r)
    (pq : q*r ≤ 10000*(p+A)) (sm : q ≤ 10000)
    (dx : 10000*d ≤ u*r) (xc : 10000*x ≤ c*r)
    (zx : z*r ≤ 1000000*x) (room : 20000*x ≤ c*r+10000*d)
    (endpt : 20000*q*(c+u)+200*c*z > 200000000*u+z*z) :
    Room r d p A x := by
  refine ⟨by omega,?_⟩
  have cs : (c:ℝ)*r ≤ 10000*((r:ℝ)-2-3*p-2*A) := by
    have g : (c:ℝ)*r+3*(10000*p)+2*(10000*A)+2*10000 ≤ 10000*(r:ℝ) := by
      exact_mod_cast pc
    linarith only [g]
  have qs : (q:ℝ)*r ≤ 10000*((p:ℝ)+A) := by exact_mod_cast pq
  have qs' : (q:ℝ) ≤ 10000 := by exact_mod_cast sm
  have ds : 10000*(d:ℝ) ≤ (u:ℝ)*r := by exact_mod_cast dx
  have xs : 10000*(x:ℝ) ≤ (c:ℝ)*r := by exact_mod_cast xc
  have zs : (z:ℝ)*r ≤ 1000000*(x:ℝ) := by exact_mod_cast zx
  have test : 20000*(q:ℝ)*(c+u)+200*(c:ℝ)*z > 200000000*(u:ℝ)+(z:ℝ)*z := by
    exact_mod_cast endpt
  have rise : 0 ≤ 200*(c:ℝ)*r-1000000*(x:ℝ)-z*r := by linarith only [xs,zs]
  have pos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have nn : 0 ≤ (r:ℝ)-2-3*p-2*A+(d:ℝ) := by
    linarith only [cs, Nat.cast_nonneg (α:=ℝ) d,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) pos.le]
  linarith only [mul_le_mul_of_nonneg_right qs nn, mul_le_mul_of_nonneg_left cs
    (show 0 ≤ (q:ℝ)*r by positivity),
    mul_le_mul_of_nonneg_right cs (Nat.cast_nonneg (α:=ℝ) x),
    mul_le_mul_of_nonneg_right ds (show 0 ≤ (10000-(q:ℝ))*r from
      mul_nonneg (sub_nonneg.mpr qs') pos.le),
    mul_le_mul_of_nonneg_right zs rise, mul_lt_mul_of_pos_right test (sq_pos_of_pos pos)]

private lemma forced {l w b z : ℕ} (hr : 10000 ≤ r) (lo : l*r ≤ 10000*m)
    (small : x ≤ r) (ps : 10000*p ≤ (w+1)*r) (fs : 10000*F ≤ b*r)
    (ok : 2*(w+1)+b < 19998)
    (test : z=0 ∨ (19998-(2*(w+1)+b))*z + 1000000*(2*(w+1)+b) ≤ 1999800*l)
    (out : Outside r m p F x) : z*r ≤ 1000000*x := by
  rcases test with rfl|test
  · simp
  have hh : (10000:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith only [hh]
  have h1 : (l:ℝ)*r ≤ 10000*(m:ℝ) := by exact_mod_cast lo
  have h2 : (x:ℝ) ≤ r := by exact_mod_cast small
  have h3 : 10000*(p:ℝ) ≤ (w+1:ℝ)*r := by exact_mod_cast ps
  have h4 : 10000*(F:ℝ) ≤ (b:ℝ)*r := by exact_mod_cast fs
  have h5 : 2*(w+1:ℝ)+b < 19998 := by exact_mod_cast ok
  have h6 : (19998-(2*(w+1:ℝ)+b))*z + 1000000*(2*(w+1:ℝ)+b) ≤ 1999800*(l:ℝ) := by
    have := Nat.cast_le (α:=ℝ) |>.mpr test
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ok.le] at this
    push_cast at this
    exact this
  have h7 : 10000*(2*(p:ℝ)+F) ≤ (2*(w+1:ℝ)+b)*r := by linarith only [h3,h4]
  have goal : (z:ℝ)*r ≤ 1000000*(x:ℝ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h5)
    by_cases d : (x:ℝ) ≤ m
    · unfold Outside at out
      apply le_of_mul_le_mul_left _ pos
      linarith only [out,hh,mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr h2),
        mul_le_mul_of_nonneg_right h1 pos.le, mul_le_mul_of_nonneg_right h6 (sq_nonneg (r:ℝ)),
        mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr d)]
    · have sz := (h1.trans (mul_le_mul_of_nonneg_left (not_le.mp d).le (by norm_num)))
      linarith only [mul_le_mul_of_nonneg_right h6 pos.le, sz,
        mul_nonneg (show 0 ≤ 2*(w+1:ℝ)+b by positivity) (sub_nonneg.mpr h2)]
  exact_mod_cast goal

private lemma band {l u w a b c q z : ℕ} (hr : 10000 ≤ r)
    (lo : l*r ≤ 10000*m) (hi : 10000*m ≤ u*r)
    (pair : 10000*(m+n) ≤ 2000*r) (bounds : Checks l u w a b c q z) : Scheme r m n := by
  obtain ⟨ll,ba,ar,qq,cut,la,lb,cc,eq,ac,bc,aa,t,zt,j1,j2⟩ := bounds
  let p := (w*r+9999)/10000
  let A := a*r/10000
  let F := b*r/10000
  have sm : 10000*n ≤ (2000-l)*r := by rw [Nat.sub_mul]; omega
  have ps : 10000*p ≤ (w+1)*r := by rw [Nat.add_mul]; omega
  have pl : w*r ≤ 10000*p := by omega
  have as' : 10000*A ≤ a*r := by omega
  have bs : 10000*F ≤ b*r := by omega
  have pc : c*r+3*(10000*p)+2*(10000*A)+2*10000 ≤ 10000*r := by
    have e := congrArg (fun x : ℕ => x*r) cc
    simp only [Nat.add_mul,Nat.mul_assoc] at e
    rw [Nat.add_mul] at ps
    omega
  have pq : q*r ≤ 10000*(p+A) := by
    have e := congrArg (fun x : ℕ => x*r) eq
    simp only [Nat.add_mul] at e
    omega
  have FA : F ≤ A := by have := Nat.mul_le_mul_right r ba; omega
  have Ar : A ≤ r := by have := Nat.mul_le_mul_right r ar; omega
  have ac' := Nat.mul_le_mul_right r ac
  refine ⟨p,A,F,?_,FA,?_,?_,?_,?_⟩
  · have psq : 10000*10000 ≤ 10000*r := by omega
    linarith only [Nat.mul_lt_mul_of_pos_right cut (show 0 < r*r by positivity),
      Nat.mul_le_mul hi sm, Nat.mul_le_mul pl pl, Nat.mul_le_mul_right r psq]
  · exact cap hr hi ps as' (by omega) (by rw [Nat.add_mul]; omega) la
  · exact cap hr sm ps bs (by omega) (by rw [Nat.add_mul]; omega) lb
  · intro d x hd hx
    have bs' := Nat.mul_le_mul_right r bc
    rw [Nat.mul_assoc] at bs'
    exact clear (z:=0) hr pc pq qq ((Nat.mul_le_mul_left _ hd).trans sm) (by omega)
      (by simp) (by omega) (by nlinarith only [j1])
  intro x hx out
  have aa' := Nat.mul_le_mul_right r aa
  rw [Nat.mul_assoc,Nat.add_mul] at aa'
  exact clear hr pc pq qq hi (by omega) (forced hr lo (hx.trans Ar) ps bs t zt out)
    (by omega) j2

private lemma select_band (hr : 10000 ≤ r) (lo : r/9 < m)
    (pair : 10000*(m+n) ≤ 2000*r) : Scheme r m n := by
  by_cases h : 10000*m ≤ 1300*r
  · exact band (l:=1111) (u:=1300) (w:=1080) (a:=1603) (b:=1061) (c:=3549) (q:=2682) (z:=0)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1341*r
  · exact band (l:=1300) (u:=1341) (w:=975) (a:=1635) (b:=813) (c:=3800) (q:=2609) (z:=0)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1354*r
  · exact band (l:=1341) (u:=1354) (w:=950) (a:=1647) (b:=761) (c:=3851) (q:=2596) (z:=1080)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1370*r
  · exact band (l:=1354) (u:=1370) (w:=947) (a:=1668) (b:=745) (c:=3818) (q:=2614) (z:=3844)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1390*r
  · exact band (l:=1370) (u:=1390) (w:=942) (a:=1694) (b:=726) (c:=3781) (q:=2635) (z:=7346)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1414*r
  · exact band (l:=1390) (u:=1414) (w:=935) (a:=1725) (b:=701) (c:=3740) (q:=2659) (z:=11863)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1443*r
  · exact band (l:=1414) (u:=1443) (w:=925) (a:=1762) (b:=672) (c:=3696) (q:=2686) (z:=17381)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1476*r
  · exact band (l:=1443) (u:=1476) (w:=913) (a:=1805) (b:=636) (c:=3646) (q:=2717) (z:=24051)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1514*r
  · exact band (l:=1476) (u:=1514) (w:=897) (a:=1853) (b:=596) (c:=3598) (q:=2749) (z:=31790)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1558*r
  · exact band (l:=1514) (u:=1558) (w:=876) (a:=1908) (b:=550) (c:=3551) (q:=2783) (z:=40900)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1608*r
  · exact band (l:=1558) (u:=1608) (w:=849) (a:=1971) (b:=498) (c:=3506) (q:=2819) (z:=51555)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1666*r
  · exact band (l:=1608) (u:=1666) (w:=815) (a:=2042) (b:=438) (c:=3466) (q:=2856) (z:=63904)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1735*r
  · exact band (l:=1666) (u:=1735) (w:=768) (a:=2125) (b:=370) (c:=3441) (q:=2892) (z:=78699)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1823*r
  · exact band (l:=1735) (u:=1823) (w:=703) (a:=2229) (b:=291) (c:=3428) (q:=2931) (z:=96762)
      hr (by omega) h pair (by unfold Checks; decide)
  by_cases h : 10000*m ≤ 1951*r
  · exact band (l:=1823) (u:=1951) (w:=597) (a:=2376) (b:=191) (c:=3452) (q:=2972) (z:=121360)
      hr (by omega) h pair (by unfold Checks; decide)
  exact band (l:=1951) (u:=2000) (w:=329) (a:=2356) (b:=52) (c:=4296) (q:=2684) (z:=165384)
    hr (by omega) (by omega) pair (by unfold Checks; decide)

private lemma cross_holes {V : Type*} {G : SimpleGraph V} {C M : Finset V} {H : ℕ}
    (bound : ∀ x ∈ M, (holes G C x).card ≤ H) :
    rect (gap G) C M ≤ (H:ℝ) * M.card := by
  unfold rect
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ M, (H:ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [gap_sum]
      exact_mod_cast bound x hx
    _ = _ := by simp [mul_comm]

private lemma upper {V : Type*} {G : SimpleGraph V} {C B : Finset V}
    (cl : G.IsClique (C:Set V)) (sub : C ⊆ B)
    (assigned : ∀ x ∈ B, (holes G C x).card ≤ p) :
    rect (gap G) B B ≤ (2*(p:ℝ)+(B \ C).card)*(B \ C).card := by
  let X := B \ C
  have out : Disjoint C X := sdiff_disjoint.symm
  have hi := gap_union (G:=G) out
  rw [show C ∪ X = B from union_sdiff_of_subset sub, gap_clique cl] at hi
  have across := cross_holes (G:=G) (C:=C) (M:=X)
    (fun x hx => assigned x (mem_sdiff.mp hx).1)
  change rect (gap G) B B ≤ (2*(p:ℝ)+X.card)*X.card
  linarith only [hi, across, within G X, Nat.cast_nonneg (α:=ℝ) X.card]

/-- Charge all marks if possible. Otherwise charge only enough of them
to violate the upper bound on the missing pairs in the assigned row. -/
private lemma earned {V : Type*} {G : SimpleGraph V} {C B M : Finset V} {H : ℕ}
    (_hr : 2 ≤ r) (low : Floor G r) (cl : G.IsClique (C:Set V))
    (sz : r = C.card + d) (sub : C ⊆ B) (dis : Disjoint B M)
    (assigned : ∀ x ∈ B, (holes G C x).card ≤ p)
    (marks : ∀ x ∈ M, (holes G C x).card ≤ H)
    (hH : H=(r-d+p-1)/2) (hroom : Room r d p A (B \ C).card) :
    2*((r:ℝ)-1)*((B.card:ℝ)-r)+2*((p:ℝ)+A)*M.card ≤ rect (gap G) B B := by
  let X := B \ C
  let L := r + d - (3*p+2*A+2*X.card+2)
  obtain ⟨space, strict⟩ := hroom
  change 3*p+2*A+2*X.card+2 ≤ r+d at space
  have lex : L + (3*p+2*A+2*X.card+2) = r+d := Nat.sub_add_cancel space
  have out : Disjoint C X := sdiff_disjoint.symm
  have pay (S : Finset V) (inc : S ⊆ M) (cap : S.card ≤ L) :
      2*((r:ℝ)-1)*((B.card:ℝ)-r)+2*((p:ℝ)+A)*S.card ≤ rect (gap G) B B := by
    have sep := dis.mono_right inc
    have lower := low (B ∪ S)
    rw [gap_union sep, card_union_of_disjoint sep] at lower
    have across : rect (gap G) B S ≤ ((H:ℝ)+X.card)*S.card := by
      rw [← Nat.cast_add]
      apply cross_holes
      intro x hx
      have eq := holes_union G out x
      rw [show C ∪ X = B from union_sdiff_of_subset sub] at eq
      rw [eq]
      exact Nat.add_le_add (marks x (inc hx)) (card_le_card (filter_subset ..))
    push_cast at lower
    have room : 2*((p:ℝ)+A)+S.card+2*((H:ℝ)+X.card)+2 ≤ 2*(r:ℝ) := by
      exact_mod_cast (show 2*(p+A)+S.card+2*(H+X.card)+2 ≤ 2*r by omega)
    linarith only [lower, across, within G S,
      mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) S.card),
      Nat.cast_nonneg (α:=ℝ) S.card]
  rcases le_total M.card L with ok|big
  · exact pay M Subset.rfl ok
  obtain ⟨S, inc, len⟩ := exists_subset_card_eq (s := M) (n := L) big
  have lo := pay S inc len.le
  have hi := upper cl sub assigned
  have lsize : (S.card:ℝ) = r-2-3*(p:ℝ)-2*A+d-2*X.card := by
    have h : (S.card:ℝ) + (3*(p:ℝ)+2*A+2*X.card+2) = (r:ℝ)+d := by
      rw [len]
      exact_mod_cast lex
    linarith only [h]
  have bsize : (B.card:ℝ) = r - (d:ℝ) + X.card := by
    have h : B.card + d = r + X.card := by
      have := card_sdiff_add_card_eq_card sub
      unfold X
      omega
    have h' : (B.card:ℝ) + d = (r:ℝ) + X.card := by exact_mod_cast h
    linarith only [h']
  have conflict := lo.trans hi
  rw [lsize,bsize] at conflict
  change 2*(r:ℝ)*d < 2*((p:ℝ)+A)*(r-2-3*(p:ℝ)-2*A+d) +
    2*(r-2-3*(p:ℝ)-2*A)*X.card-(X.card:ℝ)^2 at strict
  change 2*((r:ℝ)-1)*((r - (d:ℝ) + X.card)-r)+
    2*((p:ℝ)+A)*(r-2-3*(p:ℝ)-2*A+d-2*X.card) ≤
      (2*(p:ℝ)+X.card)*X.card at conflict
  exfalso
  linarith only [strict, conflict, Nat.cast_nonneg (α:=ℝ) d,
    Nat.cast_nonneg (α:=ℝ) X.card]

private lemma count {V : Type*} {G : SimpleGraph V} {C B : Finset V} {D J : ℕ}
    (hr : 1 ≤ r) (low : Floor G r) (cl : G.IsClique (C:Set V)) (wide : r ≤ C.card+D)
    (assigned : ∀ x ∈ B, (holes G C x).card ≤ p) (bound : Cap r p D J) :
    (B \ C).card ≤ J := by
  by_contra! h
  obtain ⟨S, ss, sx⟩ := exists_subset_card_eq (s:=B \ C) (n:=J+1) h
  have sep : Disjoint C S := sdiff_disjoint.symm.mono_right ss
  have lower := low (C ∪ S)
  rw [gap_union sep, gap_clique cl, card_union_of_disjoint sep] at lower
  have cross := cross_holes (G:=G) (C:=C) (M:=S)
    (fun x hx => assigned x (mem_sdiff.mp (ss hx)).1)
  have diag := within G S
  rw [sx] at lower cross diag
  push_cast at lower cross diag
  have strict := (Nat.cast_lt (α:=ℝ)).mpr bound
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hr,Nat.cast_one,Nat.cast_ofNat] at strict
  have width : (r:ℝ) ≤ C.card + (D:ℝ) := by exact_mod_cast wide
  have nn : (0:ℝ) ≤ r-1 := sub_nonneg.mpr (by exact_mod_cast hr)
  linarith only [lower,cross,diag,strict,mul_le_mul_of_nonneg_left width nn]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {B : V → Finset V}

/-- Every extra assigned vertex has two supporting pivots, and is charged once. -/
private lemma extras (q : Pivots G P r)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j))
    (sub : ∀ k ∈ P, singles G P k ⊆ B k) :
    ∑ k ∈ P, (B k \ singles G P k).card ≤ r := by
  have part : (P:Set V).PairwiseDisjoint (fun k => B k \ singles G P k) :=
    fun i hi j hj ne => (dis i hi j hj ne).mono sdiff_subset sdiff_subset
  rw [← card_biUnion part]
  apply le_trans _ q.doubles
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
  obtain ⟨xb,xs⟩ := mem_sdiff.mp xi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra h
  obtain ⟨j,eq⟩ := card_eq_one.mp (show (support G P x).card = 1 by
    have := q.floor x
    have := q.ceil x
    omega)
  have sj : x ∈ singles G P j := mem_filter.mpr ⟨mem_univ _,eq⟩
  by_cases same : i = j
  · subst j
    exact xs sj
  have hj : j ∈ P := (mem_filter.mp (show j ∈ support G P x by simp [eq])).1
  exact disjoint_left.mp (dis i hi j hj same) xb (sub j hj sj)

/-- Sum the floor only on the other rows. The unassigned shortfall of
the distinguished row must be covered by their missing pairs. -/
private lemma other_rows {i : V} (hi : i ∈ P) (hn : Fintype.card V = r^2+1)
    (q : Pivots G P r) (low : Floor G r)
    (cover : P.biUnion B = univ)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (B i) (B j))
    (sub : ∀ k ∈ P, singles G P k ⊆ B k)
    (assigned : ∀ k ∈ P, ∀ x ∈ B k, (holes G (singles G P k) x).card ≤ p)
    (small : ∀ k ∈ P.erase i, (B k \ singles G P k).card ≤ F)
    (sz : r = (singles G P i).card + m) :
    Outside r m p F (B i \ singles G P i).card := by
  let X := fun k => B k \ singles G P k
  let S := P.erase i
  have part : (P:Set V).PairwiseDisjoint B := fun a ha b hb => dis a ha b hb
  have total : (∑ k ∈ S, (B k).card) + (B i).card = r^2 + 1 := by
    rw [sum_erase_add _ _ hi,← card_biUnion part,cover,card_univ,hn]
  have rest : (∑ k ∈ S, (X k).card) + (X i).card ≤ r := by
    rw [sum_erase_add _ _ hi]
    exact extras q dis sub
  have xi : (B i).card + m = r + (X i).card := by
    have := card_sdiff_add_card_eq_card (sub i hi)
    unfold X
    omega
  have cnt : S.card + 1 = r := (card_erase_add_one hi).trans q.size
  have cost (k : V) (hk : k ∈ S) :
      2*((r:ℝ)-1)*((B k).card-(r:ℝ)) ≤ (2*(p:ℝ)+F)*(X k).card := by
    have kp := mem_of_mem_erase hk
    apply le_trans ((low (B k)).trans (upper (q.rowClique k kp) (sub k kp) (assigned k kp)))
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (small k hk)) _) (Nat.cast_nonneg _)
  have charged := sum_le_sum cost
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at charged
  have bsz : (∑ k ∈ S, ((B k).card:ℝ)) + (B i).card = (r:ℝ)^2+1 := by
    exact_mod_cast total
  have xsz : (∑ k ∈ S, ((X k).card:ℝ)) + (X i).card ≤ (r:ℝ) := by
    exact_mod_cast rest
  have unit : (B i).card + (m:ℝ) = r + ((X i).card:ℝ) := by exact_mod_cast xi
  have ns : (S.card:ℝ) + 1 = r := by exact_mod_cast cnt
  have excess : (∑ k ∈ S, ((B k).card:ℝ)) - S.card*(r:ℝ) = m-((X i).card:ℝ)+1 := by
    linarith only [bsz,unit,congrArg (fun z : ℝ => z*r) ns]
  rw [excess] at charged
  exact charged.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr xsz) (by positivity))

/-- Maximize twice. The cross-row product is controlled by those two
shortfalls, while the smaller cap applies on every other row. -/
private lemma combined (hr : 10000 ≤ r) (hn : Fintype.card V = r^2+1)
    (q : Pivots G P r) (low : Floor G r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      2000*r < 10000*(r-(singles G P i).card + (r-(singles G P j).card)) := by
  let C := singles G P
  let d := fun k => r - (C k).card
  have sz (k) (hk : k ∈ P) : r = (C k).card + d k := by
    have bound : (C k).card ≤ r := q.cl _ (q.rowClique k hk)
    unfold d
    omega
  obtain ⟨t,ht,hlarge⟩ := linear (by omega) hn q low (ninth (by omega))
  obtain ⟨i,hi,max₁⟩ := P.exists_max_image d ⟨t,ht⟩
  have left : (P.erase i).card + 1 = r := (card_erase_add_one hi).trans q.size
  obtain ⟨j,hj,max₂⟩ := (P.erase i).exists_max_image d
    (card_pos.mp (show 0 < (P.erase i).card by omega))
  obtain ⟨ne,jp⟩ := mem_erase.mp hj
  refine ⟨i,hi,j,jp,ne.symm,?_⟩
  by_contra! pair
  obtain ⟨p,A,F,cut,_,ca,cf,other,main⟩ :=
    select_band hr (hlarge.trans_le (max₁ t ht)) (n:=d j) pair
  have pos : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt cut)
  have test (a) (ha : a ∈ P) (b) (hb : b ∈ P) (diff : a ≠ b) :
      r + d a * d b < p*p := by
    apply lt_of_le_of_lt (Nat.add_le_add_left _ r) cut
    by_cases h : b = i
    · subst b
      rw [Nat.mul_comm (d a)]
      exact Nat.mul_le_mul_left _ (max₂ a (mem_erase.mpr ⟨diff,ha⟩))
    exact Nat.mul_le_mul (max₁ a ha) (max₂ b (mem_erase.mpr ⟨h,hb⟩))
  let H := fun k => ((C k).card + p - 1)/2
  obtain ⟨B,M,cover,dis,sub,assigned,apart,marks,hit⟩ :=
    assign (J:=H) q low test pos (fun k _ => by change (C k).card + p ≤ 2*(H k+1); unfold H; omega)
  let X := fun k => B k \ C k
  have capA (k) (hk : k ∈ P) : (X k).card ≤ A :=
    count (by omega) low (q.rowClique k hk)
      ((sz k hk).le.trans (Nat.add_le_add_left (max₁ k hk) _)) (assigned k hk) ca
  have capF (k) (hk : k ∈ P.erase i) : (X k).card ≤ F := by
    have kp := mem_of_mem_erase hk
    exact count (by omega) low (q.rowClique k kp)
      ((sz k kp).le.trans (Nat.add_le_add_left (max₂ k hk) _)) (assigned k kp) cf
  have out := other_rows hi hn q low cover dis sub assigned capF (sz i hi)
  apply balance (m:=p+A) (M:=M) (by omega) hn q.size cover dis
  intro k hk
  have good : Room r (d k) p A (X k).card := by
    by_cases h : k = i
    · subst k
      exact main _ (capA i hi) out
    have he := mem_erase.mpr ⟨h,hk⟩
    exact other _ _ (max₂ k he) (capF k he)
  have price := earned (by omega) low (q.rowClique k hk) (sz k hk) (sub k hk)
    (apart k hk) (assigned k hk) (marks k hk)
    (by have := sz k hk; unfold H; omega) good
  have holes_bound (x) (hx : x ∈ B k) : (holes G (B k) x).card ≤ p+A := by
    have e := holes_union G (show Disjoint (C k) (X k) from sdiff_disjoint.symm) x
    rw [show C k ∪ X k = B k from union_sdiff_of_subset (sub k hk)] at e
    rw [e]
    exact Nat.add_le_add (assigned k hk x hx)
      ((card_le_card (filter_subset ..)).trans (capA k hk))
  apply le_trans _ (marked_pairs holes_bound (hit k hk))
  rw [Nat.cast_add]
  exact price

end Row617.Exchange.Fifth

namespace CaseA.Model
open Row617.Exchange.Fifth
variable {V : Type*} [Fintype V] (M : Model V) {r : ℕ} {P : Finset V}

/-- Two distinct pivots have normalized shortfalls summing to more than one fifth. -/
theorem deficit_fifth (hr : 10000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r = 1) (floor : M.Floors r) (p : Pivots M.G P r) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (1:ℝ)/5 <
      (1-M.mass (singles M.G P i)) + (1-M.mass (singles M.G P j)) := by
  obtain ⟨i,hi,j,hj,ne,large⟩ := combined hr hn p (M.row_floor rate floor)
  refine ⟨i,hi,j,hj,ne,?_⟩
  have il := p.cl _ (p.rowClique i hi)
  have jl := p.cl _ (p.rowClique j hj)
  have big : 2000*(r:ℝ) <
      10000*((r:ℝ)-(singles M.G P i).card + ((r:ℝ)-(singles M.G P j).card)) := by
    exact_mod_cast large
  unfold mass
  linarith only [mul_lt_mul_of_pos_left big M.pos, rate]

#print axioms deficit_fifth
end CaseA.Model
end
