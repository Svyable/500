module

public import Uniform

@[expose] public section

/-! A degree-four hole pays for a defect anywhere in a triple fiber. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {q : W n}

def Broken (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  Valid C q a b c ∧ ∃ r, Same a b c q r ∧ Valid C r a b c ∧ (dirs C r).card ≠ 4

noncomputable def transfer (C : Finset (W n)) (q : W n) (a b c : Fin n) : ℤ :=
  if Valid C q a b c then
    if (dirs C q).card = 4 then (if Broken C q a b c then 1 else 0) else -2
  else 0

theorem other_unique {a b c : Fin n} {v r u A X Y : W n}
    (hr : Other v r a b c A X Y) (hu : Other v u a b c A X Y) : r = u := by
  funext i
  by_cases ia : i = a
  · subst i; exact hr.2.1.trans hu.2.1.symm
  by_cases ib : i = b
  · subst i; exact hr.2.2.1.trans hu.2.2.1.symm
  by_cases ic : i = c
  · subst i; exact hr.2.2.2.trans hu.2.2.2.symm
  exact (hr.1 i ⟨ia,ib,ic⟩).symm.trans (hu.1 i ⟨ia,ib,ic⟩)

theorem transfer_total (h : Trifferent C) (a b c : Fin n) :
    (∑ q, transfer C q a b c) ≤ 0 := by
  rw [← sum_fiberwise univ (key a b c)]
  apply sum_nonpos
  intro v _
  let F := univ.filter fun q => key a b c q = v
  change (∑ q ∈ F, transfer C q a b c) ≤ 0
  by_cases bad : ∃ q ∈ F, Valid C q a b c ∧ (dirs C q).card ≠ 4
  · obtain ⟨q,mq,vq,dq⟩ := bad
    have eq := (mem_filter.mp mq).2
    obtain ⟨A,D,B,E,X,Y,s⟩ := frame_exists h vq.2.2.2 vq.1 vq.2.1 vq.2.2.1
    obtain ⟨r,o⟩ := s.exists_other
    obtain ⟨u,p⟩ := s.flip.exists_other
    have mr : r ∈ F := mem_filter.mpr ⟨mem_univ _, (same_key.mpr o.1).symm.trans eq⟩
    have mu : u ∈ F := mem_filter.mpr ⟨mem_univ _, (same_key.mpr p.1).symm.trans eq⟩
    have bd (w : W n) (mw : w ∈ F) :
        transfer C w a b c ≤ (if r = w then 1 else 0) +
          (if u = w then 1 else 0) - (if q = w then 2 else 0) := by
      by_cases e : q = w
      · subst w; simp only [transfer,ite_eq_left vq,ite_eq_right dq,ite_true]; split_ifs <;> decide
      rw [ite_eq_right e]
      by_cases vw : Valid C w a b c
      · have alt := s.alternatives h vw.2.2.2 (same_key.mp (eq.trans (mem_filter.mp mw).2.symm))
        have cases : r = w ∨ u = w :=
          (alt.resolve_left e).imp (other_unique o) (other_unique p)
        unfold transfer
        rcases cases with hr|hu
        · rw [ite_eq_left hr]; split_ifs <;> decide
        · rw [ite_eq_left hu]; split_ifs <;> decide
      · rw [transfer,ite_eq_right vw]; split_ifs <;> decide
    exact (sum_le_sum bd).trans (by simp [sum_sub_distrib,sum_add_distrib,mq,mr,mu])
  · apply sum_nonpos
    intro q mq
    have nb : ¬ Broken C q a b c := by
      rintro ⟨_,r,same,vr,dr⟩
      exact bad ⟨r,mem_filter.mpr ⟨mem_univ _,(same_key.mpr same).symm.trans
        (mem_filter.mp mq).2⟩,vr,dr⟩
    unfold transfer
    rw [ite_eq_right nb]
    split_ifs <;> decide

def triples (d : ℕ) : ℤ := (d:ℤ) * ((d-1:ℕ):ℤ) * ((d-2:ℕ):ℤ)

theorem triple_count (C : Finset (W n)) (q : W n) :
    (∑ a, ∑ b, ∑ c, if Valid C q a b c then (1:ℤ) else 0) = triples (dirs C q).card := by
  let S := dirs C q
  have eq (a b c : Fin n) : Valid C q a b c ↔ a ∈ S ∧ b ∈ S.erase a ∧ c ∈ (S.erase a).erase b := by
    simp only [Valid,Triple,S,mem_erase,mem_dirs]
    grind only
  have count (a b : Fin n) : (∑ c, if Valid C q a b c then (1:ℤ) else 0) =
      if a ∈ S then (if b ∈ S.erase a then (((S.erase a).erase b).card:ℤ) else 0) else 0 := by
    by_cases ma : a ∈ S
    · by_cases mb : b ∈ S.erase a
      · simp only [eq,ma,mb,true_and,ite_true,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]
      · simp only [eq,ma,mb,true_and,false_and,ite_false,ite_true,sum_const_zero]
    · simp only [eq,ma,false_and,ite_false,sum_const_zero]
  have inner (a : Fin n) : (∑ b, ∑ c, if Valid C q a b c then (1:ℤ) else 0) =
      if a ∈ S then (∑ b ∈ S.erase a, (((S.erase a).erase b).card : ℤ)) else 0 := by
    by_cases ma : a ∈ S
    · simp only [count,ma,ite_true,sum_ite_mem,univ_inter]
    · simp only [count,ma,ite_false,sum_const_zero]
  rw [sum_congr rfl (fun a _ => inner a),sum_ite_mem,univ_inter]
  have f (a : Fin n) (ma : a ∈ S) :
      (∑ b ∈ S.erase a, (((S.erase a).erase b).card : ℤ)) =
        ((S.card-1:ℕ):ℤ) * ((S.card-2:ℕ):ℤ) := by
    rw [sum_congr rfl (fun b mb => show (((S.erase a).erase b).card : ℤ) =
      ((S.card-2:ℕ):ℤ) by rw [card_erase_of_mem mb,card_erase_of_mem ma,Nat.sub_sub]),
      sum_const,nsmul_eq_mul,card_erase_of_mem ma]
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,← mul_assoc]
  rfl

theorem score_floor (h : Trifferent C) (q : W n) :
    ((dirs C q).card : ℤ) * (((dirs C q).card - 1 : ℕ) : ℤ) * floorScore (dirs C q).card ≤
      ∑ a, ∑ b, ∑ c, score C q a b c := by
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_subset (subset_univ (dirs C q)) ?_).le
  · apply sum_le_sum
    intro a ma
    rw [← card_erase_of_mem ma, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_subset (subset_univ ((dirs C q).erase a)) ?_).le
    · exact sum_le_sum fun _ mb => pair_score h ma mb
    · intro b _ hb
      apply sum_eq_zero
      intro c _
      have nv : ¬ Valid C q a b c := fun v => hb
        (mem_erase.mpr ⟨v.1.symm,mem_dirs.mpr v.2.2.2.2.1⟩)
      simp [score,nv]
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    apply sum_eq_zero
    intro c _
    have nv : ¬ Valid C q a b c := fun v => ha (mem_dirs.mpr v.2.2.2.1)
    simp [score,nv]


theorem margin (d : ℕ) (hd : d ≠ 4) :
    32*(d:ℤ) - 128 + 1 ≤ 2*((d:ℤ)*((d-1:ℕ):ℤ)*floorScore d) - 2*triples d := by
  by_cases big : 5 ≤ d
  · unfold floorScore triples
    rw [ite_eq_left big,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_one,Nat.cast_ofNat]
    have t : (0:ℤ) ≤ d-5 := by omega
    linarith only [t,sq_nonneg ((d:ℤ)-5),mul_nonneg t (sq_nonneg ((d:ℤ)-5))]
  · interval_cases d <;> first | contradiction | decide

noncomputable def faults (C : Finset (W n)) : Finset (W n) :=
  (holes C).filter fun q => (dirs C q).card ≠ 4 ∨ ∃ a b c, Broken C q a b c

theorem transport (h : Trifferent C) :
    32 * contacts C + ((faults C).card : ℤ) ≤ 128 * ((holes C).card : ℤ) := by
  have point (q : W n) :
      32 * ((dirs C q).card : ℤ) + (if q ∈ faults C then 1 else 0) -
        128 * (if EmptyBox C q then 1 else 0) ≤
        2 * (∑ a, ∑ b, ∑ c, score C q a b c) + ∑ a, ∑ b, ∑ c, transfer C q a b c := by
    have lo := score_floor h q
    by_cases e : EmptyBox C q
    · rw [ite_eq_left e]
      by_cases d : (dirs C q).card = 4
      · have z : 0 ≤ ∑ a, ∑ b, ∑ c, score C q a b c := by
          simpa [d,floorScore] using lo
        have nn (a b c : Fin n) : 0 ≤ transfer C q a b c := by
          unfold transfer
          rw [ite_eq_left d]
          split_ifs <;> decide
        by_cases bad : q ∈ faults C
        · obtain ⟨a,b,c,br⟩ := (mem_filter.mp bad).2.resolve_left (not_not.mpr d)
          have lb : 1 ≤ ∑ i, ∑ j, ∑ k, transfer C q i j k := by
            have one : 1 ≤ transfer C q a b c := by simp [transfer,d,br,br.1]
            exact one.trans ((single_le_sum (f := fun k => transfer C q a b k)
              (fun k _ => nn _ _ k) (mem_univ c)).trans
              ((single_le_sum (f := fun j => ∑ k, transfer C q a j k)
              (fun j _ => sum_nonneg fun k _ => nn _ j k) (mem_univ b)).trans
              (single_le_sum (f := fun i => ∑ j, ∑ k, transfer C q i j k)
              (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => nn i j k) (mem_univ a))))
          rw [ite_eq_left bad,d]
          omega
        · have lb : 0 ≤ ∑ i, ∑ j, ∑ k, transfer C q i j k :=
            sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => nn i j k
          rw [ite_eq_right bad,d]
          omega
      · have tr (a b c : Fin n) : transfer C q a b c =
            -2 * (if Valid C q a b c then (1:ℤ) else 0) := by
          by_cases v : Valid C q a b c <;> simp [transfer,v,d]
        simp only [tr,← mul_sum,triple_count]
        have := margin _ d
        split <;> linarith
    · have hn (a : Fin n) : ¬ PairAt C q a := fun p => e (fun _ hx => hole h p hx)
      have hd : dirs C q = ∅ := by ext; simp [hn]
      have hs (a b c : Fin n) : ¬ Valid C q a b c := fun v => hn a v.2.2.2.1
      simp [faults,holes,e,hd,score,transfer,hs]
  have zero (f : W n → Fin n → Fin n → Fin n → ℤ)
      (hf : ∀ a b c, ∑ q, f q a b c ≤ 0) : (∑ q, ∑ a, ∑ b, ∑ c, f q a b c) ≤ 0 := by
    rw [sum_comm]
    apply sum_nonpos
    intro a _
    rw [sum_comm]
    apply sum_nonpos
    intro b _
    rw [sum_comm]
    exact sum_nonpos fun c _ => hf a b c
  have hh := sum_le_sum (s := univ) (fun q _ => point q)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,
    sum_add_distrib,← mul_sum] at hh
  rw [show univ.filter (fun q => q ∈ faults C) = faults C by ext; simp] at hh
  unfold contacts holes
  linarith only [hh,zero _ (fixed h),zero _ (transfer_total h)]

noncomputable def toll (C : Finset (W n)) : ℚ := (faults C).card / (4 * (3:ℚ)^n)

theorem charged_moment (h : Trifferent C) :
    (∑ I, ((I.card : ℚ) - 4) * coll C I) + ((faults C).card : ℚ)/16 ≤
      8 * 3^n - 8 * C.card * 2^n := by
  have pack : 32 * (contacts C : ℚ) + ((faults C).card : ℚ) ≤ 128 * ((holes C).card : ℚ) := by
    exact_mod_cast transport h
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  rw [contact_moment h]
  linarith [occupancy h]

theorem finite_toll (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + toll C ≤
      32 + 2 * n * (5/14 * (28/29:ℚ)^n * density C ^ 2 + 3/8 * (29/30:ℚ)^n * density C) +
      2048 * (27/32:ℚ)^n * density C ^ 2 := by
  have dh : toll C * (4 * 3^n) = ((faults C).card : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_size C
  have high := charged_moment h
  have f : 3^n * density C = (C.card : ℚ) * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow]
    norm_num
  have g (a : ℚ) :
      3^n * a^n * density C ^ 2 = (C.card : ℚ)^2 * (3 * a * (2/3:ℚ)^2)^n := by
    unfold density
    rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
    ring
  have g1 := g 1
  have g2 := g (28/29)
  have g3 := g (27/32)
  have g4 := congrArg (fun x : ℚ => (29/30:ℚ)^n * x) f
  have t : (29/30:ℚ)^n * ((C.card : ℚ) * 2^n) =
      C.card * (29/24:ℚ)^n * (8/5:ℚ)^n := by
    rw [mul_left_comm,mul_assoc (C.card : ℚ),← mul_pow,← mul_pow]
    norm_num
  change (29/30:ℚ)^n * (3^n * density C) = _ at g4
  rw [t] at g4
  norm_num at g1 g2 g3
  have eq : (24/29:ℚ)^n * (14/9:ℚ)^n = (112/87:ℚ)^n := by rw [← mul_pow]; norm_num
  rw [mul_assoc (5/14 * (C.card : ℚ)^2),eq] at low
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g3,congrArg (fun x : ℚ => n*x) g1,
    congrArg (fun x : ℚ => n*x) g2,congrArg (fun x : ℚ => n*x) g4]

/-- Any fixed positive density of faulty holes improves the leading constant. -/
theorem leading_gap (h : Trifferent C) (hn : 64 ≤ n) :
    (n:ℚ)*density C^2 + 5*density C + toll C ≤ 32 := by
  obtain ⟨ha,hb⟩ := threshold_coefficients n (by omega)
  have hm := (density_bounds h).1
  have small : density C ≤ 19/26 := by
    by_contra! bad
    have big : (64:ℚ) ≤ n := by exact_mod_cast hn
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 19/26) bad.le 2
    linarith only [all_sizes h,mul_le_mul big sq (sq_nonneg _) (Nat.cast_nonneg _)]
  linarith only [finite_toll h,mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),
    mul_le_mul_of_nonneg_right hb hm,mul_le_mul_of_nonneg_right small hm]

theorem below (h : Trifferent C) (hn : 64 ≤ n) (δ : ℚ)
    (many : δ * 3^n ≤ (faults C).card) :
    (n:ℚ) * density C^2 ≤ 32 - δ/4 := by
  have t : δ/4 ≤ toll C := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℚ) < 4) (pow_pos (by norm_num) n))).mpr
    linarith only [many]
  linarith only [leading_gap h hn,t,(density_bounds h).1]

end Contact399
