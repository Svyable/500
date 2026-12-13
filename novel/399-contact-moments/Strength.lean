module

public import Generators

@[expose] public section

/-! Choose each new generator to fill a positive fraction of the
missing four-coordinate patterns while avoiding the forbidden cosets. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open scoped Classical
variable {n t : ℕ} {B : Finset (W n)}

def Full (B : Finset (W n)) :=
  ∀ f : Fin 4 → Fin n, Function.Injective f → ∀ z : W 4, ∃ x ∈ B, x ∘ f = z

theorem exact_count (s : Space B) (full : Full B)
    {f : Fin 4 → Fin n} (inj : Function.Injective f) (z : W 4) :
    B.card = 81 * countAt B f z := by
  have same (p q : W 4) : countAt B f p ≤ countAt B f q := by
    obtain ⟨a,ma,e⟩ := full f inj (q-p)
    apply card_le_card_of_injOn (fun x => x+a)
    · intro x mx
      obtain ⟨m,h⟩ := mem_filter.mp mx
      exact mem_filter.mpr ⟨s.add m ma,show x ∘ f + a ∘ f = q by rw [h,e,add_sub_cancel]⟩
    exact fun _ _ _ _ h => add_right_cancel h
  have eq (p : W 4) : (B.filter fun x => x ∘ f = p).card = countAt B f z :=
    le_antisymm (same p z) (same z p)
  have e := sum_card_fiberwise_eq_card_filter B univ (fun x => x ∘ f)
  simp only [eq,mem_univ,filter_true,sum_const,card_univ,W,Fintype.card_fun,
    Fintype.card_fin,smul_eq_mul] at e
  exact e.symm

theorem balanced (s : Space B) (full : Full B) : Balanced B := by
  intro f inj z
  have := exact_count s full inj z
  omega

noncomputable def missing (B : Finset (W n)) :=
  (univ : Finset ((Fin 4 → Fin n) × W 4)).filter fun p =>
    Function.Injective p.1 ∧ ¬∃ x ∈ B, x ∘ p.1 = p.2

noncomputable def allow (B : Finset (W n)) := (reject B)ᶜ

noncomputable def fixes (B : Finset (W n)) (v : W n) :=
  (missing B).filter fun p => v ∘ p.1 = p.2

theorem repair (s : Space B) (v : W n) :
    (missing (grow B v)).card + (fixes B v).card ≤ (missing B).card := by
  have cut : missing (grow B v) ⊆ missing B \ fixes B v := by
    intro p mp
    obtain ⟨_,inj,no⟩ := mem_filter.mp mp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,inj,fun ⟨x,m,e⟩ =>
      no ⟨x,old _ _ m,e⟩⟩,fun h => no ⟨v,new s v,(mem_filter.mp h).2⟩⟩
  exact (Nat.add_le_add_right (card_le_card cut) _).trans
    (card_sdiff_add_card_eq_card (show fixes B v ⊆ missing B from filter_subset _ _)).le

theorem improve (s : Space B) (size : 162 * (reject B).card ≤ 3^n) :
    ∃ v ∉ reject B, 162 * (missing (grow B v)).card ≤ 161 * (missing B).card := by
  have a : (allow B).card + (reject B).card = 3^n := by
    rw [allow,card_compl,Nat.sub_add_cancel (reject B).card_le_univ]
    simp [W]
  have p := Nat.pow_pos (by decide : 0 < 3) (n := n)
  have pos : 0 < (allow B).card := by omega
  have si : Space (univ : Finset (W n)) := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  have fi : Full (univ : Finset (W n)) := by
    intro f inj z
    obtain ⟨x,e⟩ := inj.surjective_comp_right z
    exact ⟨x,mem_univ _,e⟩
  have many (d : (Fin 4 → Fin n) × W 4) (m : d ∈ missing B) :
      (allow B).card ≤ 162 * ((allow B).filter fun v => v ∘ d.1 = d.2).card := by
    have u := exact_count si fi (mem_filter.mp m).2.1 d.2
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at u
    have sub : (univ.filter fun v : W n => v ∘ d.1 = d.2) ⊆
        ((allow B).filter fun v => v ∘ d.1 = d.2) ∪ reject B := by
      intro v mv
      by_cases e : v ∈ reject B
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr e,(mem_filter.mp mv).2⟩)
    have q : countAt univ d.1 d.2 ≤ countAt (allow B) d.1 d.2 + (reject B).card := (card_le_card sub).trans (card_union_le _ _)
    change (allow B).card ≤ 162 * countAt (allow B) d.1 d.2
    omega
  have e := sum_le_sum many
  simp only [sum_const,smul_eq_mul,← mul_sum,card_filter] at e
  rw [sum_comm] at e
  obtain ⟨v,mv,hi⟩ := exists_max_image (allow B) (fun u => (fixes B u).card) (card_pos.mp pos)
  have h := sum_le_sum hi
  rw [sum_const,smul_eq_mul] at h
  have main : (missing B).card * (allow B).card ≤ 162 * ((allow B).card * (fixes B v).card) :=
    e.trans (Nat.mul_le_mul_left _ (by simpa only [fixes,card_filter] using h))
  rw [mul_comm (missing B).card,mul_left_comm] at main
  have bound := Nat.le_of_mul_le_mul_left main pos
  refine ⟨v,mem_compl.mp mv,?_⟩
  have := repair s v
  omega

theorem extend (ht : 9 ≤ t) (len : n = 8400*t)
    {H : Finset (W n)} (s : Space H) (w : Band (Wide n) H) (sz : H.card = 3^t)
    (i : ℕ) (hi : i ≤ t) :
    ∃ B : Finset (W n), H ⊆ B ∧ Space B ∧ Band (Wide n) B ∧ B.card = 3^t * 3^i ∧
      162^i * (missing B).card ≤ 161^i * (missing H).card := by
  induction i with
  | zero => exact ⟨H,Subset.rfl,s,w,by simp [sz],by simp⟩
  | succ i ih =>
    obtain ⟨C,sub,sc,wc,cc,d⟩ := ih (by omega)
    have cap : (C.card:ℚ) ≤ ((9:ℕ):ℚ)^t := by
      have e : C.card ≤ 9^t := by
        rw [cc,show (9:ℕ)=3*3 by decide,mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast e
    obtain ⟨v,fresh,gain⟩ := improve sc (rejected (show n = 300*(28*t) by omega)
      (price 9 28 cap (by unfold delta; decide +kernel) ht))
    refine ⟨grow C v,sub.trans (old C v),space_grow sc v,band_grow sc wc ?_,?_,?_⟩
    · intro x mx
      have e := accepted fresh x mx
      unfold Narrow at e
      unfold Wide
      omega
    · rw [card_grow sc (outside sc fresh),cc,pow_succ,mul_assoc]
    · rw [pow_succ,pow_succ,mul_assoc,mul_assoc]
      apply (Nat.mul_le_mul_left _ gain).trans
      rw [mul_left_comm,mul_left_comm (161^i)]
      exact Nat.mul_le_mul_left _ d

set_option maxRecDepth 4096 in
theorem clear {t : ℕ} (ht : 40000 ≤ t) :
    161^t * ((8400*t)^4 * 81) < 162^t := by
  induction t, ht using Nat.le_induction with
  | base =>
    have cert : 2*161^200 ≤ 162^200 := by decide +kernel
    rw [show (40000:ℕ)=200*200 by decide,pow_mul,pow_mul,mul_comm]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left cert 200)
    rw [mul_pow (2:ℕ) (161^200)]
    exact Nat.mul_lt_mul_of_pos_right (show (8400*(200*200))^4*81 < (2:ℕ)^200 by decide +kernel) (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 161)))
  | succ t ht ih =>
    have e : 8400*(t+1)*40000 ≤ 8400*t*40001 := by
      rw [mul_assoc,mul_assoc (8400:ℕ) t]
      apply Nat.mul_le_mul_left
      rw [Nat.succ_mul, show t*40001=t*40000+t by ring]
      exact Nat.add_le_add_left ht _
    have a := Nat.pow_le_pow_left e 4
    rw [mul_pow _ (40000:ℕ),mul_pow _ (40001:ℕ)] at a
    have b : 161*(8400*(t+1))^4 ≤ 162*(8400*t)^4 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (40000:ℕ)^4 by decide)
      rw [mul_assoc,mul_assoc (162:ℕ)]
      apply (Nat.mul_le_mul_left 161 a).trans
      rw [mul_left_comm (161:ℕ),mul_left_comm (162:ℕ)]
      exact Nat.mul_le_mul_left _ (by decide)
    rw [pow_succ,pow_succ]
    calc
      _ = 161^t * (161 * (8400*(t+1))^4) * 81 := by ring
      _ ≤ 161^t * (162 * (8400*t)^4) * 81 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
      _ = 161^t * ((8400*t)^4 * 81) * 162 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem complete (ht : 40000 ≤ t) (len : n = 8400*t)
    {H : Finset (W n)} (s : Space H) (w : Band (Wide n) H) (sz : H.card = 3^t) :
    ∃ B : Finset (W n), H ⊆ B ∧ Space B ∧ Band (Wide n) B ∧ B.card = 9^t ∧ Full B := by
  obtain ⟨C,sub,sc,wc,cc,d⟩ := extend (by omega) len s w sz t le_rfl
  have b : (missing H).card ≤ (8400*t)^4 * 81 := by
    simpa only [Fintype.card_prod,W,Fintype.card_fun,Fintype.card_fin,len,show (3:ℕ)^4 = 81 by decide]
      using (missing H).card_le_univ
  have l := (d.trans (Nat.mul_le_mul_left _ b)).trans_lt (clear ht)
  refine ⟨C,sub,sc,wc,by rw [cc,← mul_pow,show (3:ℕ)*3=9 by decide],?_⟩
  intro f inj z
  by_contra no
  have m : (f,z) ∈ missing C := mem_filter.mpr ⟨mem_univ _,inj,no⟩
  have p := Nat.mul_le_mul_left (162^t) (show 1 ≤ (missing C).card from card_pos.mpr ⟨_,m⟩)
  rw [mul_one] at p
  exact l.not_ge p

end Contact399.Linear
