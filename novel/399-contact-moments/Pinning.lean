module

public import Faces

@[expose] public section

/-! Every small prescription in the agreement coordinates of a live
pair extends to a good mask. This holds for adversarial prescriptions. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {B Q : Finset (W n)} {x y q : W n} {I : Finset (Fin n)}

noncomputable def pinned (x y : W n) (I : Finset (Fin n)) (z : W n) :=
  (partners x y).filter fun q => Agree I q z

theorem pinned_count (sub : I ⊆ agreements x y) (z : W n) :
    (pinned x y I z).card * 3^I.card = (partners x y).card := by
  let S := fun i => univ.filter fun t : Fin 3 =>
    (t = x i ↔ t = y i) ∧ (i ∈ I → t = z i)
  have e : pinned x y I z = Fintype.piFinset S := by
    ext q
    rw [pinned,mem_filter,compatible]
    simp [S,Agree,Fintype.mem_piFinset,forall_and]
  have each (i : Fin n) : (S i).card = if i ∈ agreements x y \ I then 3 else 1 := by
    have count : ∀ a b : Fin 3, (univ.filter fun t => (t = a ↔ t = b)).card =
        if a = b then 3 else 1 := by decide +kernel
    by_cases hi : i ∈ I
    · have eq := (mem_filter.mp (sub hi)).2
      have one : ∀ a : Fin 3, (univ.filter fun b => b = a).card = 1 := by decide +kernel
      simp [S,hi,eq,one]
    · simp [S,hi,count,agreements]
  rw [e,Fintype.card_piFinset,partner_count]
  simp only [each,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,← pow_add,
    card_sdiff_add_card_eq_card sub]

theorem mask_budget {k : ℕ} (h : 12000 * k ≤ n) : eps n * (3:ℚ)^k ≤ 1 := by
  have cert : (9999/10000:ℚ)^12000 * 3 ≤ 1 := by
    have a : (9999/10000:ℚ)^100 ≤ 9905/10000 := by decide +kernel
    have b : (9905/10000:ℚ)^120 * 3 ≤ 1 := by decide +kernel
    rw [show 12000 = 100 * 120 by decide,pow_mul]
    apply le_trans _ b
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a _) (by norm_num)
  unfold eps
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (pow_nonneg (by norm_num) _)).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by norm_num) cert

theorem budget (h : 12000 * I.card ≤ n) : eps n * (3:ℚ)^I.card ≤ 1 := mask_budget h

theorem Live.pin (e : Live Q x y) (sub : I ⊆ agreements x y) (h : 12000 * I.card ≤ n)
    (z : W n) : ∃ q ∈ Q, q ∈ partners x y ∧ Agree I q z := by
  by_contra! miss
  have ds : Disjoint (pinned x y I z) (Q ∩ partners x y) := by
    apply disjoint_left.mpr
    intro q mq m
    exact miss q (mem_inter.mp m).1 (mem_filter.mp mq).1 (mem_filter.mp mq).2
  have sub' : pinned x y I z ∪ (Q ∩ partners x y) ⊆ partners x y :=
    union_subset (filter_subset _ _) inter_subset_right
  have l := card_le_card sub'
  rw [card_union_of_disjoint ds,partner_count] at l
  have ll : ((pinned x y I z).card:ℚ) + (Q ∩ partners x y).card ≤
      (3:ℚ)^(agreements x y).card := by exact_mod_cast l
  have eq : ((pinned x y I z).card:ℚ) * (3:ℚ)^I.card =
      (3:ℚ)^(agreements x y).card := by
    have t := pinned_count sub z
    rw [partner_count] at t
    exact_mod_cast t
  have h' := mul_le_mul_of_nonneg_left (budget h) (Nat.cast_nonneg (α := ℚ) (pinned x y I z).card)
  linarith only [ll,e.frequent,h',congrArg (fun t => eps n * t) eq]

/-- Every prescription may depend on the pair. The whole matching is
isolated against the original code, including any discarded vertices. -/
def Prescribed (B : Finset (W n)) (x : W n) : Prop :=
    ∃ Y ⊆ B, (1404/1000:ℚ)^n ≤ Y.card ∧ ∀ y ∈ Y,
      x ≠ y ∧ Middle n (agreements x y).card ∧
      ∀ I ⊆ agreements x y, 12000 * I.card ≤ n → ∀ z : W n,
        ∃ q : W n, Agree I q z ∧ q ∈ partners x y ∧
          ∃ D ⊆ B, (1219/1000:ℚ)^n ≤ D.card ∧ x ∈ D ∧ y ∈ D ∧
            ∀ u ∈ D, ∃ v ∈ D, u ≠ v ∧ Middle n (agreements u v).card ∧
              q ∈ partners u v ∧ ∀ w ∈ B, hits q w ⊆ agreements u v ↔ w = u ∨ w = v

theorem from_network (hc : Trifferent B) (mx : x ∈ B)
    (deg : (1404/1000:ℚ)^n ≤ (neighbors B Q x).card)
    (count : ∀ q ∈ Q, (1219/1000:ℚ)^n ≤ (endpoints B Q q).card) : Prescribed B x := by
  refine ⟨neighbors B Q x,filter_subset _ _,deg,?_⟩
  intro y hy
  obtain ⟨my,live⟩ := mem_filter.mp hy
  refine ⟨live.distinct,live.middle,?_⟩
  intro I sub k z
  obtain ⟨q,mq,p,ag⟩ := live.pin sub k z
  have rev {u v : W n} (hu : u ∈ B) (hv : v ∈ B) (l : Live Q u v)
      (m : q ∈ partners u v) : v ∈ endpoints B Q q := by
    refine mem_filter.mpr ⟨hv,u,hu,?_,?_⟩
    · unfold Live; rw [gain_symm]; exact l
    · rwa [partner_symm]
  refine ⟨q,ag,p,endpoints B Q q,filter_subset _ _,count q mq,
    mem_filter.mpr ⟨mx,y,my,live,p⟩,rev mx my live p,?_⟩
  intro u mu
  obtain ⟨hu,v,hv,l,m⟩ := mem_filter.mp mu
  exact ⟨v,rev hu hv l m,l.distinct,l.middle,m,fun _ hw => private_fiber hc hu hv l.distinct m hw⟩

theorem prescribed_matching (hc : Trifferent B) (rich : Rich n B) (mx : x ∈ B) :
    Prescribed B x := by
  obtain ⟨_,Q,deg,count⟩ := rich
  exact from_network hc mx (deg x mx).1 count

theorem Prescribed.mono {C : Finset (W n)} (hx : Prescribed B x)
    (sub : B ⊆ C) (h : Trifferent C) : Prescribed C x := by
  obtain ⟨Y,s,m,p⟩ := hx
  refine ⟨Y,s.trans sub,m,fun y hy => ?_⟩
  obtain ⟨ne,mid,pin⟩ := p y hy
  refine ⟨ne,mid,fun I hi k z => ?_⟩
  obtain ⟨q,eq,a,D,d,nD,mx,my,pairs⟩ := pin I hi k z
  refine ⟨q,eq,a,D,d.trans sub,nD,mx,my,fun u mu => ?_⟩
  obtain ⟨v,mv,uv,md,e,_⟩ := pairs u mu
  exact ⟨v,mv,uv,md,e,fun _ hw => private_fiber h (sub (d mu)) (sub (d mv)) uv e hw⟩

/-- Finite dichotomy for every trifferent code. No regularity, distance
or first-failure assumption on the input code. -/
theorem finite_dichotomy (hc : Trifferent B) :
    B.card * 200000^n < 10000000 * 299997^n ∨
      99997 * B.card ≤ 100000 * (B.filter (Prescribed B)).card := by
  by_cases big : 10000000*rho^n ≤ density B
  · right
    obtain ⟨D,V,opt⟩ := maximize B
    refine (opt.size hc big).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro u mu
    have hd : Trifferent D := fun x hx y hy z hz => hc x (opt.1 hx) y (opt.1 hy) z (opt.1 hz)
    exact mem_filter.mpr ⟨opt.1 mu,(from_network hd mu (opt.branch big mu)
      (fun _ mq => opt.matching hc mq)).mono opt.1 hc⟩
  left
  have t := mul_lt_mul_of_pos_right (lt_of_not_ge big)
    (pow_pos (by norm_num : (0:ℚ) < 300000) n)
  unfold density at t
  rw [mul_assoc,mul_assoc (10000000:ℚ),← mul_pow,← mul_pow,
    show (2/3:ℚ)*300000 = 200000 by norm_num,
    show rho*300000 = 299997 by unfold rho; norm_num] at t
  exact_mod_cast t

end Contact399
