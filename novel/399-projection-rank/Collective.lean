import Bands

/-! A uniform exponential saving for codes missing a closed family of triples. -/
namespace ProofAtlas500.Trifference.Network
open Finset
variable {n : ℕ} {C : Finset (Word n)} {S : Block n}

private theorem triple_order {α : Type} [DecidableEq α] {a b d : α}
    (P : α → α → α → Prop)
    (p : P a b d) (r : P a d b) (s : P b a d) (u : P b d a)
    (v : P d a b) (w : P d b a) :
    ∀ x ∈ ({a,b,d} : Finset α), ∀ y ∈ ({a,b,d} : Finset α), ∀ z ∈ ({a,b,d} : Finset α),
      x ≠ y → x ≠ z → y ≠ z → P x y z := by
  intro x hx y hy z hz xy xz yz
  simp only [mem_insert,mem_singleton] at hx hy hz
  grind

def loss : ℕ := 192 * slots^3

/-- Arbitrary lists at each of three levels can be avoided simultaneously. -/
theorem find_triple (hn : 9000 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (hsize : loss * 5999^n < C.card * 4000^n)
    (L : Lists n) : ∃ B, Valid C S B ∧ Clear L B := by
  let K := slots^3 * (3 * 2^(width n))
  have hg : 2 * K * 3^(n-S.card) < C.card * 2^(n-S.card) := by
    rw [hs]
    apply Nat.lt_of_mul_lt_mul_right (a := 4000^n)
    calc
      _ = loss * (2^(5*(n/900)) * 3^(n-n/100) * 4000^n) := by
        unfold K width loss
        rw [pow_add]
        ring
      _ ≤ loss * (2^(n-n/100) * 5999^n) := Nat.mul_le_mul_left _ (estimate hn)
      _ = loss * 5999^n * 2^(n-n/100) := by ring
      _ < C.card * 4000^n * 2^(n-n/100) :=
        Nat.mul_lt_mul_of_pos_right hsize (Nat.pow_pos (by decide))
      _ = _ := by ring
  obtain ⟨q,hq⟩ := large_good hn hc hf hs L hg
  let G := good C S L q
  let F := ban C S L q
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd,e,f,p,r,s,u,v,w⟩ :=
    select (R := slots) (Nat.lt_succ_self _) G F
      (fun _ hx y _ => ban_size hc hs hx y)
      (fun _ _ _ _ => mem_insert_self ..) hq (color S) (fun _ _ => eight _)
  let B : Finset (Word n) := {a,b,d}
  have sub : B ⊆ G := by
    intro x hx
    simp only [B,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have mono : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z →
      color S x y = color S a b := by
    apply triple_order (fun x y _ => color S x y = color S a b)
    · rfl
    · exact e.symm
    · exact swap_color ..
    · exact f.symm
    · exact (swap_color ..).trans e.symm
    exact (swap_color ..).trans f.symm
  have gaps (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :=
    all_gaps hn hf hs (sub hx) (sub hy) (sub hz) xz yz
      ((mono x hx y hy z hz xy xz yz).trans (mono x hx z hz y hy xz xy yz.symm).symm)
      ((mono x hx y hy z hz xy xz yz).trans (mono y hy z hz x hx yz xy.symm xz.symm).symm)
  have off := triple_order (fun x y z => z ∉ F x y) p r s u v w
  have sz : B.card = 3 := by simp [B,ab,ad,bd]
  refine ⟨B,⟨fun _ h => (mem_filter.mp (sub h)).1,sz,gaps⟩,
    fun _ hx _ hy ne => noY (sub hx) (sub hy) ne,?_⟩
  intro x hx y hy z hz xy xz yz
  exact ⟨past_ban (sub hy) (sub hz) xy xz (off x hx y hy z hz xy xz yz)
    (off x hx z hz y hy xz xy yz.symm),
    noZ (sub hx) (sub hy) (sub hz) xy (gaps x hx y hy z hz xy xz yz).2⟩

open scoped Classical in
theorem force (hn : 9000 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (hsize : loss * 5999^n < C.card * 4000^n) :
    ∃ F : Family n, Closed C S F := by
  let D := C.powerset.filter (Valid C S)
  apply minimal (F := D) (fun _ h => (mem_filter.mp h).2)
  intro L
  obtain ⟨B,hv,he⟩ := find_triple hn hc hf hs hsize L
  exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hv.1,hv⟩,he⟩

theorem collective (hn : 9000 ≤ n) (hc : Trifferent C) (hs : S.card = n/100)
    (hsize : (loss + 1) * 5999^n < C.card * 4000^n) :
    ∃ A ⊆ C, far n A ∧ ∃ F : Family n, Closed A S F := by
  obtain ⟨A,sub,ht,hd,hg⟩ := expurgate hc (7*n/50)
  have hv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  have h := Nat.mul_le_mul_right (4000^n) hg
  have := hv.trans (Nat.pow_le_pow_left (by decide : 5997 ≤ 5999) _)
  rw [add_mul] at h
  rw [add_mul,one_mul] at hsize
  exact ⟨A,sub,hd,force hn ht hd hs (by omega)⟩

#print axioms find_triple
#print axioms force
#print axioms collective
end ProofAtlas500.Trifference.Network
