import Pack
import Bridge

namespace SmoothTransfer.Pack
open Finset

variable {idx : Nat → Nat} {D H q lo u n need len pts : ℕ}

theorem good_mul {xs : List ℕ} (h : good idx 1 D lo xs u = true) :
    good idx q D lo xs u = true := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨⟨h.1.1, fun y hy => ?_⟩, ih h.2⟩
    obtain ⟨hne,he⟩ := h.1.2 y hy
    rw [one_mul] at he
    refine ⟨hne, Nat.mod_eq_zero_of_dvd ?_⟩
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) _

theorem liftTicket (h : Ticket idx 1 D lo u n need len pts) :
    Ticket idx q D lo u n need len pts := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  refine ⟨a, ?_, rfl, rfl⟩
  induction a generalizing lo u n need with
  | done => exact ha
  | put xs a ih =>
    simp only [check, Bool.and_eq_true] at ha ⊢
    exact ⟨good_mul ha.1, ih ha.2⟩
  | cut b l r il ir =>
    simp only [check, Bool.and_eq_true] at ha ⊢
    exact ⟨⟨ha.1.1, il ha.1.2⟩, ir ha.2⟩

def Free (A : Finset ℕ) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ x*y

/-- Pull a forbidden pair back along multiplication by q. -/
theorem demand_scaled {N m : ℕ} {A : Finset ℕ} (ha : Free A)
    (hq : 0 < q) (hm : 0 < m) {a : Pack} (h : check idx q D a 1 0 0 0 = true)
    (ht : 1 ≤ N/(q*m)) :
    a.demand (N/(q*m)) ≤ (gaps D N (q*m) A).card := by
  classical
  let B := (Icc 1 (N/q)).filter fun x => q*x ∈ A
  have hb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ x+y ∣ q*x*y := by
    intro x hx y hy hne hd
    apply ha _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
      (fun e => hne (Nat.eq_of_mul_eq_mul_left hq e))
    rw [← Nat.left_distrib, show q*x*(q*y) = q*(q*x*y) by ac_rfl]
    exact Nat.mul_dvd_mul_left q hd
  rw [← Nat.div_div_eq_div_mul] at ht ⊢
  have pay' := sound h hm ht hb
  simp only [zero_add] at pay'
  refine pay'.trans ((card_le_card (filter_subset _ _ :
    avail idx D (N/q) m B 0 ⊆ gaps D (N/q) m B)).trans ?_)
  refine card_le_card_of_injOn (fun x => q*x) ?_ ?_
  · intro x hx
    obtain ⟨hx',s,hs,e⟩ := mem_filter.mp hx
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hx'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hl,
      by change q*x ≤ N; rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hu⟩,
      fun hy => hn (mem_filter.mpr ⟨hi,hy⟩)⟩,s,hs,by change q*x = q*m*s; rw [e,mul_assoc]⟩
  · intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_left hq e

def Earn (D H q v : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N (A : Finset ℕ), Free A →
    N * v ≤ ((∑ m ∈ rough H N, (gaps D N (q*m) A).card) + C) * 10000000000000000

theorem earn {v : ℕ} (ticket : Ticket idx q D 1 0 0 0 len pts)
    (hq : 0 < q) (hh : 0 < H)
    (hv : v * (q*H) ≤ pts * H.totient * 1000000) : Earn D H q v := by
  classical
  obtain ⟨a,h,_,rfl⟩ := ticket
  let I := (univ : Finset (Fin a.keys.length))
  let b (i : Fin a.keys.length) := a.keys[i.val]
  have hb (i) : 0 < b i := lower h _ (List.getElem_mem _)
  refine ⟨I.card * H.totient, ?_⟩
  intro N A ha
  let R := rough H N
  let f (i) := N / (b i*q) / H
  have count : ∑ i ∈ I, f i * H.totient ≤ ∑ m ∈ R, (gaps D N (q*m) A).card := by
    calc
      _ ≤ ∑ i ∈ I, (R.filter fun m => b i ≤ N/(q*m)).card := by
        refine sum_le_sum fun i _ => (blocks H (f i)).trans (card_le_card ?_)
        intro m hm
        obtain ⟨hi,hcop⟩ := mem_filter.mp hm
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        have he := hu.trans (Nat.div_mul_le_self (N/(b i*q)) H)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hl,he.trans (Nat.div_le_self _ _)⟩,hcop⟩,?_⟩
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq hl), ← mul_assoc, mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos (hb i) hq)).mp he
      _ = ∑ m ∈ R, (I.filter fun i => b i ≤ N/(q*m)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        refine sum_le_sum fun m hm => ?_
        have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
        by_cases ht : 1 ≤ N/(q*m)
        · rw [card_filter]
          exact (Fin.sum_univ_fun_getElem a.keys
            (fun x => if x ≤ N/(q*m) then (1 : ℕ) else 0)).le.trans
              (demand_scaled ha hq hm' h ht)
        · have he : (I.filter fun i => b i ≤ N/(q*m)) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun i hi => ht ((hb i).trans_le (mem_filter.mp hi).2)
          rw [he, card_empty]
          exact Nat.zero_le _
  have he : (∑ i ∈ I, 10000000000 / b i) = a.score := by
    rw [← score_keys]
    exact Fin.sum_univ_fun_getElem a.keys (fun x => 10000000000 / x)
  have hw : N * a.score * H.totient ≤
      ((∑ m ∈ R, (gaps D N (q*m) A).card) + I.card * H.totient) * (q*H*10000000000) := by
    rw [← he]
    calc
      _ ≤ ∑ i ∈ I, (f i * H.totient + H.totient) * (q*H*10000000000) := by
        rw [mul_sum, sum_mul]
        refine sum_le_sum fun i _ => ?_
        have hh' : N ≤ b i*q*H*(f i + 1) := by
          unfold f
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.lt_mul_div_succ N (Nat.mul_pos (Nat.mul_pos (hb i) hq) hh)).le
        calc
          _ ≤ b i*q*H*(f i + 1)*(10000000000/b i)*H.totient :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh')
          _ = (f i * H.totient + H.totient) * (q*H*(b i*(10000000000/b i))) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
      _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right count _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hh)
  have h₁ := Nat.mul_le_mul_left N hv
  have h₂ := Nat.mul_le_mul_right 1000000 hw
  change N * v * (q*H) ≤ ((∑ m ∈ R, (gaps D N (q*m) A).card) + I.card * H.totient) *
    10000000000000000 * (q*H)
  linarith only [h₁,h₂]

/-- Separate rough factors divisible by q from those still rough for Hq. -/
theorem splitEarn {v w : ℕ} (hbig : 1 < q) (hcop : H.Coprime q)
    (left : Earn D H q v) (right : Earn D (H*q) 1 w) : Earn D H 1 (v+w) := by
  classical
  have hq : 0 < q := by omega
  obtain ⟨C,hC⟩ := left
  obtain ⟨E,hE⟩ := right
  refine ⟨C+E,?_⟩
  intro N A ha
  let G := fun m => (gaps D N m A).card
  let R := (rough H N).filter fun m => q*m ≤ N
  let L := R.image (q*·)
  let T := rough (H*q) N
  have hl : ∑ m ∈ rough H N, G (q*m) = ∑ m ∈ L, G m := by
    unfold L
    rw [sum_image (show Set.InjOn (q*·) (R : Set ℕ) from
      fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq e)]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro m hm hnot
    have hgt : ¬ q*m ≤ N := fun h => hnot (mem_filter.mpr ⟨hm,h⟩)
    have hz : gaps D N (q*m) A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz',s,_,rfl⟩ := mem_filter.mp hz
      obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_sdiff.mp hz').1
      have hs : 0 < s := Nat.pos_of_mul_pos_left hp
      exact hgt ((Nat.le_mul_of_pos_right _ hs).trans hu)
    simp [G,hz]
  have dis : Disjoint L T := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨m,_,rfl⟩ := mem_image.mp hz
    have he := (Nat.coprime_mul_iff_left.mp (mem_filter.mp ht).2).2
    have hq' := he.eq_one_of_dvd (dvd_mul_right q m)
    exact False.elim (by omega)
  have sub : L ∪ T ⊆ rough H N := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hu⟩ := mem_filter.mp hm
      obtain ⟨hl',hc⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq (mem_Icc.mp hl').1,hu⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hcop,hc⟩⟩
    · obtain ⟨hi,hc⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi,(Nat.coprime_mul_iff_left.mp hc).1⟩
  have hs : (∑ m ∈ L, G m) + ∑ m ∈ T, G m ≤ ∑ m ∈ rough H N, G m := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset sub
  have h1 := hC N A ha
  have h2 := hE N A ha
  simp only [one_mul] at h2 ⊢
  rw [← hl] at hs
  rw [mul_add]
  refine (Nat.add_le_add h1 h2).trans ?_
  rw [← add_mul, add_add_add_comm]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _)

theorem finish {v : ℕ} (e : Earn D D 1 v) (hv : 2702530000000000 < v) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Icc 1 N → Free A →
      1000000 * A.card < 729747 * N := by
  classical
  obtain ⟨C,hC⟩ := e
  refine ⟨C * 10000000000000000 + 1,?_⟩
  intro N hn A ha hf
  let G (m : ℕ) := gaps D N m A
  have dis : (rough D N : Set ℕ).PairwiseDisjoint G := by
    intro m hm n hn' hne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,ex⟩ := (mem_filter.mp hz).2
    obtain ⟨y,hy,ey⟩ := (mem_filter.mp hw).2
    exact hne (unique_part (mem_filter.mp hm).2 (mem_filter.mp hn').2 hx hy (ex.symm.trans ey))
  have sub : (rough D N).biUnion G ⊆ Icc 1 N \ A := by
    intro z hz
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hm).1
  have hs := card_le_card sub
  rw [card_biUnion dis,card_sdiff_of_subset ha,Nat.card_Icc] at hs
  simp only [Nat.add_sub_cancel,G] at hs
  have h := hC N A hf
  simp only [one_mul] at h
  have size : A.card ≤ N := by simpa using card_le_card ha
  have h' := Nat.mul_le_mul_left N (show 2702530000000000 + 1 ≤ v from hv)
  omega

end SmoothTransfer.Pack
