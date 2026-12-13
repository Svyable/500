module

public import Conflict

@[expose] public section

/-! The twin count gives A ≤ 4 Z for the contact count A. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {q r : W n} {a b c : Fin n}

def key (a b c : Fin n) (q : W n) : W n :=
  fun i => if i ≠ a ∧ i ≠ b ∧ i ≠ c then q i else 0

theorem same_key : key a b c q = key a b c r ↔ Same a b c q r := by
  constructor
  · intro e i hi
    simpa [key,show i ≠ a ∧ i ≠ b ∧ i ≠ c from hi] using congrFun e i
  · intro h
    funext i
    unfold key
    split
    · exact h i (by assumption)
    · rfl

def Valid (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Triple C q a b c

noncomputable def score (C : Finset (W n)) (q : W n) (a b c : Fin n) : ℤ :=
  if Valid C q a b c then (if Twin C q a b c then 2 else if (dirs C q).card = 3 then -1 else 0) else 0

theorem small (v : Valid C r a b c) (no : ¬ ∃ k, Outside a b c k ∧ PairAt C r k) :
    ¬ Twin C r a b c ∧ (dirs C r).card = 3 := by
  refine ⟨fun ⟨k,hk,hp,_⟩ => no ⟨k,hk,hp⟩,?_⟩
  obtain ⟨ab,ac,bc,ha,hb,hc⟩ := v
  have e : dirs C r = {a,b,c} := by
    ext i
    simp only [mem_dirs,mem_insert,mem_singleton]
    constructor
    · intro hi
      by_contra! hn
      exact no ⟨i,hn,hi⟩
    rintro (rfl|rfl|rfl) <;> assumption
  simp [e,ab,ac,bc]

theorem fiber (h : Trifferent C) (a b c : Fin n) (v : W n) :
    (∑ q : W n with key a b c q = v, score C q a b c) ≤ 0 := by
  let F := univ.filter fun q => key a b c q = v
  change (∑ q ∈ F, score C q a b c) ≤ 0
  by_cases pos : ∃ q ∈ F, Valid C q a b c ∧ Twin C q a b c
  · obtain ⟨q,mq,vq,tq⟩ := pos
    obtain ⟨ab,ac,bc,t⟩ := vq
    obtain ⟨A,D,B,E,X,Y,s⟩ := frame_exists h t ab ac bc
    obtain ⟨r,o⟩ := s.exists_other
    obtain ⟨u,p⟩ := s.flip.exists_other
    have eq : key a b c q = v := (mem_filter.mp mq).2
    have mr : r ∈ F := mem_filter.mpr ⟨mem_univ _, (same_key.mpr o.1).symm.trans eq⟩
    have mu : u ∈ F := mem_filter.mpr ⟨mem_univ _, (same_key.mpr p.1).symm.trans eq⟩
    have vr : Valid C r a b c := by
      obtain ⟨rb,rx,rd,ry,ra,re⟩ := s.regroup o
      exact ⟨ab,ac,bc,⟨B,X,rb,rx,s.tb.ne s.tx bc⟩,⟨D,Y,rd,ry,s.td.ne s.ty ac⟩,
        ⟨A,E,ra,re,s.ta.ne s.te ab⟩⟩
    have vu : Valid C u a b c := by
      obtain ⟨re,ry,ra,rx,rd,rb⟩ := s.flip.regroup p
      exact ⟨ab,ac,bc,⟨E,Y,re,ry,s.te.ne s.ty bc⟩,⟨A,X,ra,rx,s.ta.ne s.tx ac⟩,
        ⟨D,B,rd,rb,s.td.ne s.tb ab⟩⟩
    have qr : q ≠ r := fun e => s.tx.miss a ac (o.2.1.symm.trans (congrFun e.symm a))
    have qu : q ≠ u := fun e => s.ty.miss a ac (p.2.1.symm.trans (congrFun e.symm a))
    have ru : r ≠ u := fun e => s.xa (o.2.1.symm.trans ((congrFun e a).trans p.2.1))
    have bd (w : W n) (mw : w ∈ F) :
        score C w a b c ≤ (if q = w then 2 else 0) -
          (if r = w then 1 else 0) - (if u = w then 1 else 0) := by
      have hw := same_key.mp (eq.trans (mem_filter.mp mw).2.symm)
      obtain ⟨nr,sr⟩ := small vr (s.no_extension h o tq)
      obtain ⟨nu,su⟩ := small vu (s.flip.no_extension h p tq)
      by_cases e : q = w
      · subst w; simp [score,Valid,ab,ac,bc,t,tq,qr.symm,qu.symm]
      by_cases f : r = w
      · subst w; simp [score,vr,nr,sr,qr,ru.symm]
      by_cases g : u = w
      · subst w; simp [score,vu,nu,su,qu,ru]
      simp only [score,ite_eq_right e,ite_eq_right f,ite_eq_right g]
      split
      next vw =>
        have nt : ¬ Twin C w a b c := by
          rcases s.alternatives h vw.2.2.2 hw with hq|ho|hp
          · contradiction
          · exact (small vw (s.no_extension h ho tq)).1
          · exact (small vw (s.flip.no_extension h hp tq)).1
        rw [ite_eq_right nt]; split <;> decide
      · decide
    exact (sum_le_sum bd).trans (by simp [sum_sub_distrib,mq,mr,mu])
  · push Not at pos
    apply sum_nonpos
    intro q mq
    unfold score
    split
    next hv => rw [ite_eq_right (pos q mq hv)]; split <;> decide
    · exact le_rfl

theorem fixed (h : Trifferent C) (a b c : Fin n) :
    (∑ q : W n, score C q a b c) ≤ 0 := by
  rw [← sum_fiberwise univ (key a b c)]
  exact sum_nonpos fun v _ => fiber h a b c v

/-- For a fixed pair of axes, the remaining directions fall in two classes.
Orient both contact pairs at a. Agreement of the first words at b then
implies agreement of the second words at b as well. -/
theorem match_pair {i j : Fin n} {x y z w : W n}
    (h : Trifferent C) (hb : PairAt C q b) (oi : Outside a b i j)
    (ib : i ≠ b) (hx : Touch C q i x) (hy : Touch C q i y) (xy : x ≠ y)
    (hz : Touch C q j z) (hw : Touch C q j w) (zw : z ≠ w)
    (xa : x a = z a) (ya : y a = w a) (xb : x b = z b) :
    Twin C q a b i := by
  have := opposite h hx hy xy hb ib
  have := opposite h hz hw zw hb oi.2.1
  have := hy.miss b ib.symm
  have := hw.miss b oi.2.1.symm
  have := hx.miss b ib.symm
  have yb : y b = w b := by omega
  refine ⟨j,oi,⟨z,w,hz,hw,zw⟩,fun u hu => ?_⟩
  rcases unique_touch h hx hy hu xy with rfl|rfl
  · exact ⟨z,hz,xa.symm,xb.symm⟩
  · exact ⟨w,hw,ya.symm,yb.symm⟩

theorem at_most_one (h : Trifferent C) (ha : PairAt C q a) (hb : PairAt C q b)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, i ≠ a ∧ i ≠ b ∧ PairAt C q i) (big : 3 ≤ S.card) :
    (S.filter fun c => ¬ Twin C q a b c).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨mi,ni⟩ := mem_filter.mp hi
  obtain ⟨mj,nj⟩ := mem_filter.mp hj
  by_contra ij
  obtain ⟨k,mk,kj⟩ := exists_mem_ne (s := S.erase i) (by rw [card_erase_of_mem mi]; omega) j
  obtain ⟨ki,mk⟩ := mem_erase.mp mk
  obtain ⟨ia,ib,pi⟩ := hs i mi
  obtain ⟨ja,jb,pj⟩ := hs j mj
  obtain ⟨ka,kb,pk⟩ := hs k mk
  obtain ⟨x,y,hx,hy,xy⟩ := pi
  obtain ⟨z,w,hz,hw,zw,za,wa⟩ :=
    orient h pj ha ja (hx.miss a ia.symm) (hy.miss a ia.symm) (opposite h hx hy xy ha ia)
  obtain ⟨u,v,hu,hv,uv,ua,va⟩ :=
    orient h pk ha ka (hx.miss a ia.symm) (hy.miss a ia.symm) (opposite h hx hy xy ha ia)
  rcases two _ _ _ _ (hx.miss b ib.symm) (hz.miss b jb.symm) (hu.miss b kb.symm) with e|e|e
  · exact ni (match_pair h hb ⟨ja,jb,Ne.symm ij⟩ ib hx hy xy hz hw zw za.symm wa.symm e)
  · exact ni (match_pair h hb ⟨ka,kb,ki⟩ ib hx hy xy hu hv uv ua.symm va.symm e)
  · exact nj (match_pair h hb ⟨ka,kb,kj⟩ jb hz hw zw hu hv uv
      (za.trans ua.symm) (wa.trans va.symm) e)

def floorScore (d : ℕ) : ℤ := if 5 ≤ d then 2 * (d : ℤ) - 6 else if d = 3 then -1 else 0

theorem pair_score (h : Trifferent C) (ma : a ∈ dirs C q) (mb : b ∈ (dirs C q).erase a) :
    floorScore (dirs C q).card ≤ ∑ c, score C q a b c := by
  obtain ⟨ba,mb⟩ := mem_erase.mp mb
  let S := ((dirs C q).erase a).erase b
  have ms (i : Fin n) : i ∈ S ↔ i ≠ b ∧ i ≠ a ∧ PairAt C q i := by simp [S]
  have size : S.card = (dirs C q).card - 2 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,mb⟩),card_erase_of_mem ma]; omega
  have big : 2 ≤ (dirs C q).card := one_lt_card.mpr ⟨b,mb,a,ma,ba⟩
  let d := (dirs C q).card
  let cost : ℤ := if d = 3 then 3 else 2
  have eq : (∑ c, score C q a b c) =
      ∑ c ∈ S, (2 - cost * (if ¬ Twin C q a b c then 1 else 0) : ℤ) := by
    rw [← sum_filter_of_ne (p := fun c => c ∈ S)]
    · rw [show univ.filter (fun c => c ∈ S) = S by ext; simp]
      refine sum_congr rfl fun c mc => ?_
      obtain ⟨cb,ca,pc⟩ := (ms c).mp mc
      have hv : Valid C q a b c := ⟨ba.symm,ca.symm,cb.symm,mem_dirs.mp ma,mem_dirs.mp mb,pc⟩
      by_cases ht : Twin C q a b c <;> by_cases he : (dirs C q).card = 3 <;> simp [score,hv,ht,cost,d,he]
    · intro i _ hi
      by_contra hn
      have nv : ¬ Valid C q a b i := fun v => hn ((ms i).mpr ⟨v.2.2.1.symm,v.2.1.symm,v.2.2.2.2.2⟩)
      exact hi (by simp [score,nv])
  rw [eq,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul]
  unfold floorScore
  split
  next hd =>
    have bound := at_most_one h (mem_dirs.mp ma) (mem_dirs.mp mb) S
      (fun i hi => by obtain ⟨ib,ia,p⟩ := (ms i).mp hi; exact ⟨ia,ib,p⟩) (by omega)
    have hc : cost = 2 := by simp [cost,d,show (dirs C q).card ≠ 3 by omega]
    rw [hc]
    omega
  · have := card_filter_le S (fun c => ¬ Twin C q a b c)
    unfold cost d
    split <;> omega

theorem tangent (d : ℕ) :
    16 * (d : ℤ) - 64 + |(d : ℤ) - 4| ^ 3 ≤ (d : ℤ) * ((d - 1 : ℕ) : ℤ) * floorScore d := by
  by_cases hd : 6 ≤ d
  · unfold floorScore
    rw [ite_eq_left (by omega : 5 ≤ d), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hn : (0 : ℤ) ≤ d - 6 := by omega
    rw [abs_of_nonneg (show (0:ℤ) ≤ d - 4 by omega)]
    have hc := mul_nonneg (mul_nonneg hn hn) hn
    linarith [sq_nonneg ((d : ℤ) - 6)]
  · interval_cases d <;> decide

theorem mask_score (h : Trifferent C) (q : W n) :
    16 * ((dirs C q).card : ℤ) - 64 + |((dirs C q).card : ℤ) - 4| ^ 3 ≤ ∑ a, ∑ b, ∑ c, score C q a b c := by
  apply (tangent _).trans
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

noncomputable def contacts (C : Finset (W n)) : ℤ := ∑ q : W n, ((dirs C q).card : ℤ)

def EmptyBox (C : Finset (W n)) (q : W n) : Prop := ∀ x ∈ C, ∃ i, x i = q i

noncomputable def holes (C : Finset (W n)) : Finset (W n) := univ.filter (EmptyBox C)

/-- Unnormalized third absolute moment around degree four, over empty boxes only. -/
noncomputable def deviation (C : Finset (W n)) : ℤ :=
  ∑ q ∈ holes C, |((dirs C q).card : ℤ) - 4| ^ 3

theorem deviation_nonneg (C : Finset (W n)) : 0 ≤ deviation C :=
  sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

theorem stability (h : Trifferent C) :
    16 * contacts C + deviation C ≤ 64 * ((holes C).card : ℤ) := by
  have zero : (∑ q : W n, ∑ a, ∑ b, ∑ c, score C q a b c) ≤ 0 := by
    rw [sum_comm]
    apply sum_nonpos
    intro a _
    rw [sum_comm]
    apply sum_nonpos
    intro b _
    rw [sum_comm]
    exact sum_nonpos fun c _ => fixed h a b c
  have point (q : W n) : 16 * ((dirs C q).card : ℤ) - 64 * (if EmptyBox C q then 1 else 0)
      + (if EmptyBox C q then |((dirs C q).card : ℤ) - 4| ^ 3 else 0)
      ≤ ∑ a, ∑ b, ∑ c, score C q a b c := by
    by_cases e : EmptyBox C q
    · simpa [e] using mask_score h q
    have hn (a : Fin n) : ¬ PairAt C q a := fun p => e (fun _ hx => hole h p hx)
    have hd : dirs C q = ∅ := by ext; simp [hn]
    have hs (a b c : Fin n) : ¬ Valid C q a b c := fun v => hn a v.2.2.2.1
    simp [e,hd,score,hs]
  have hh := (sum_le_sum (s := univ) (fun q _ => point q)).trans zero
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_boole,← sum_filter] at hh
  unfold contacts deviation holes
  linarith

theorem packing (h : Trifferent C) : contacts C ≤ 4 * ((holes C).card : ℤ) := by
  linarith [stability h,deviation_nonneg C]

end Contact399
