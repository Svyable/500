import Greedy
import Network

namespace ProofAtlas500.Trifference.Network
open Finset
namespace Model
abbrev N (t : ℕ) := 3012*t+1
abbrev R (t : ℕ) := 2^(N t / 25) + 1
abbrev Tag (t : ℕ) := Fin (4*t) → Bool
abbrev Key (t : ℕ) (α : Type := Fin (R t)) := Tag t × α
abbrev Idx (t : ℕ) (α : Type := Fin (R t)) := Fin 3 × Key t α
abbrev Coord (t : ℕ) := Option (Fin 3 × (Fin (1000*t) ⊕ Fin (4*t)))
variable {t : ℕ}

noncomputable def loc (t : ℕ) : Coord t ≃ Fin (N t) :=
  Fintype.equivFinOfCardEq (by simp [Coord,N]; omega)

def cross (a b c : Fin 3) := a ≠ b ∧ a ≠ c ∧ b ≠ c

structure Body (t : ℕ) (α : Type := Fin (R t)) where
  p : Word (1000*t)
  u : Key t α → Word (1000*t)
  inj : Function.Injective u
  ne : ∀ i, u i ≠ p
  A : Finset (Word (1000*t))
  hp : p ∈ A
  hu : ∀ i, u i ∈ A
  tri : Trifferent A
  sep : Separated A (430*t)

set_option exponentiation.threshold 2000 in
theorem exists_body (ht : 2 ≤ t) : Nonempty (Body t) := by
  obtain ⟨A,hc,hd,hs⟩ := scaled_supply (m := 1000) (d := 430) (k := 125)
    (show 0 < t by omega) (by decide) (by decide)
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_le hs)
  have hk : Fintype.card (Key t) < 2^(125*t) := by
    simp only [Key,Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,R]
    have e : 2^(N t/25)+1 < 2^(121*t) := by
      have h : 2^(N t/25+1) ≤ 2^(121*t) := Nat.pow_le_pow_right (by decide) (by unfold N; omega)
      rw [pow_succ] at h
      have : 2 ≤ 2^(N t/25) := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ N t/25 by unfold N; omega)
      omega
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (by decide : 0 < 2)))
    rw [← pow_add,show 4*t+121*t = 125*t by omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Key t) (β := ↥(A.erase p))
    (by rw [Fintype.card_coe,card_erase_of_mem hp]; omega)
  exact ⟨p,fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),
    fun i => (mem_erase.mp (e i).property).1,A,hp,
    fun i => (mem_erase.mp (e i).property).2,hc,hd⟩

variable {α : Type}
variable (B : Body t α)
def part (a : Fin 3) (i : Idx t α) := if i.1 = a then B.u i.2 else B.p
def marker (a : Fin 3) (j : Fin (4*t)) (i : Idx t α) : Fin 3 :=
  if i.1 = a then (if i.2.1 j then 2 else 0) else if i.1 < a then
    (if i.1 = 0 then 0 else 1) else (if i.1 = 2 then 1 else 0)

noncomputable def word (i : Idx t α) : Word (N t) := fun k =>
  match (loc t).symm k with
  | none => i.1
  | some (a,.inl j) => part B a i j
  | some (a,.inr j) => marker a j i

@[simp] theorem head_word (i : Idx t α) : word B i (loc t none) = i.1 := by simp [word]
@[simp] theorem body_word (i : Idx t α) (a : Fin 3) (j : Fin (1000*t)) :
    word B i (loc t (some (a,.inl j))) = part B a i j := by simp [word]
@[simp] theorem flag_word (i : Idx t α) (a : Fin 3) (j : Fin (4*t)) :
    word B i (loc t (some (a,.inr j))) = marker a j i := by simp [word]

theorem own {i j : Idx t α} (h : i ≠ j) : part B i.1 i ≠ part B i.1 j := by
  unfold part
  rw [ite_eq_left rfl]
  split
  next e => exact fun g => h (Prod.ext e.symm (B.inj g))
  exact B.ne _

theorem inj : Function.Injective (word B) := by
  intro i j h
  by_contra ne
  apply own B ne
  funext k
  simpa using congrFun h (loc t (some (i.1,.inl k)))

theorem mem_part (a : Fin 3) (i : Idx t α) : part B a i ∈ B.A := by
  unfold part
  split
  · exact B.hu _
  exact B.hp

variable [Fintype α]
noncomputable def code := (univ : Finset (Idx t α)).image (word B)

theorem triff : Trifferent (code B) := by
  intro x hx y hy z hz xy xz yz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  by_cases h : cross i.1 j.1 k.1
  · exact ⟨loc t none,by simpa only [head_word,cross] using h⟩
  have e : ∃ a, (i.1 = a ∨ j.1 = a) ∧ (i.1 = a ∨ k.1 = a) ∧ (j.1 = a ∨ k.1 = a) := by
    unfold cross at h
    by_cases g : i.1 = j.1 ∨ i.1 = k.1
    · exact ⟨i.1,by grind⟩
    exact ⟨j.1,by grind⟩
  obtain ⟨a,h1,h2,h3⟩ := e
  have aux (u v : Idx t α) (ne : word B u ≠ word B v) (ha : u.1 = a ∨ v.1 = a) :
      part B a u ≠ part B a v := by
    rcases ha with e|e
    · rw [← e]; exact own B (mt (congrArg _) ne)
    rw [← e]; exact Ne.symm (own B (mt (congrArg _) ne.symm))
  obtain ⟨l,hl⟩ := B.tri _ (mem_part B a i) _ (mem_part B a j) _ (mem_part B a k)
    (aux i j xy h1) (aux i k xz h2) (aux j k yz h3)
  exact ⟨loc t (some (a,.inl l)),by simpa only [body_word] using hl⟩

theorem separated : far (N t) (code B) := by
  intro x hx y hy xy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have h := B.sep _ (mem_part B i.1 i) _ (mem_part B i.1 j) (own B (mt (congrArg _) xy))
  apply lt_of_lt_of_le (lt_of_le_of_lt (show 7*N t/50 ≤ 430*t by unfold N; omega) h)
  apply card_le_card_of_injOn (fun l => loc t (some (i.1,.inl l)))
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [body_word] using (mem_filter.mp hl).2⟩
  intro l _ m _ e
  simpa using (loc t).injective e

end Model
end ProofAtlas500.Trifference.Network
