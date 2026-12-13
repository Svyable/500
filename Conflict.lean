module

public import Ordered
public import Evaluate
public import Immediate

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]

lemma fresh3 (h : 5 ≤ p) (i j k : D) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ x y z, out i j k x ∧ out i j k y ∧ out i j k z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have u : ({i,j,k} : Finset D).card = 3 := by simp [ij,ik,jk]
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Finset D).card < (univ : Finset D).card by omega)
  have v : ({x,i,j,k} : Finset D).card = 4 := by rw [card_insert_of_notMem hx,u]
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,i,j,k} : Finset D).card < (univ : Finset D).card by omega)
  have w : ({y,x,i,j,k} : Finset D).card = 5 := by rw [card_insert_of_notMem hy,v]
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,x,i,j,k} : Finset D).card < (univ : Finset D).card by omega)
  simp at hx hy hz
  exact ⟨x,y,z,hx,hy.2,hz.2.2,Ne.symm hy.1,Ne.symm hz.2.1,Ne.symm hz.1⟩

omit hp in
lemma independent (h : 5 ≤ p) (O U T P C : ℤ)
    (f : packet (table O U T P C) (code (1:K) (-1) (-1) (-1) 1 (-1)) = 0)
    (g : packet (table O U T P C) (code (-1:K) 1 (-1) 1 (-1) (-1)) = 0)
    (l : packet (table O U T P C) (code (-1:K) 1 (-1) (-1) (-1) 1) = 0) :
    (T:K) + P - 3 * U = 0 := by
  obtain ⟨a,b,c⟩ := evaluate (K := K) O U T P C
  rw [a] at f
  rw [b] at g
  rw [c] at l
  have ne : (3:K) ≠ 0 := by
    have u : ((3:ℕ) : K) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (by decide)
      (by omega : 3 < p) ((CharP.cast_eq_zero_iff K p 3).mp e)
    simpa using u
  have two := odd_ne K (by omega : 2 < p)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two two) ne)
  calc
    _ = 3 * ((6 * (U:K) - 16 * (P:K) + 8 * (C:K)) - (18 * (U:K) - 12 * (T:K) - 12 * (P:K) + 8 * (C:K)))
        + 4 * (6 * (P:K) - 6 * (T:K)) := by ring
    _ = _ := by rw [f,g,l]; simp

lemma total3 (K : Type*) [Field K] [CharP K p] (h : 2 < p)
    {a b i j k x y : D} (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (xy : x ≠ y) :
    (W a b i j k x : K) = mass3 a b i j k k x i + (mass3 a b i j k k x j : K) -
      3 * mass3 a b i j k k x y := by
  let f := mass3 a b i j k k x
  have mi := x0.1
  have mj := x0.2.1
  have mk := x0.2.2
  have u (r : D) :
      f r = f y + (if r=i then f i - f y else 0) + (if r=j then f j - f y else 0) -
        (if r=k then f y else 0) - (if r=x then f y else 0) := by
    by_cases ri : r=i
    · subst r; simp [ij,ik,mi.symm,add_comm]
    by_cases rj : r=j
    · subst r; simp [ij.symm,jk,mj.symm,add_comm]
    by_cases rk : r=k
    · subst r
      have z : f k = 0 := zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by simp)
      simp [ik.symm,jk.symm,mk.symm,z]
    by_cases rx : r=x
    · subst r
      have z : f x = 0 := zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by simp)
      simp [mi,mj,mk,z]
    simp only [ite_eq_right ri,ite_eq_right rj,ite_eq_right rk,ite_eq_right rx,add_zero,sub_zero]
    exact align2 (even_size h) x0 ⟨ri,rj,rk⟩ (Ne.symm rx) x0 y0 xy
  have w : W a b i j k x = ∑ r, f r :=
    Latin.marginal (fun L : Latin D => (L.row a = 1 ∧ L.row b i = k) ∧ L.row b j = x)
      (fun L => L.row b k)
  conv_rhs at w => arg 2; ext r; rw [u]
  rw [w]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,Fintype.card_option,ZMod.card,f]
  simp
  ring


lemma forced (h : 5 ≤ p) {a b i j k x y z : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (fail : ∀ r, placed (couple a b 1 B r) = 0)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    (W a b i j k x : K) = 0 := by
  have hp' : 2 < p := by omega
  have ready := packet_zero (even_size hp') (by simp [ZMod.card] : (Fintype.card D : K) = 1)
    ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign fail
  have e := ready l m n lm ln mn
  have f := ready l n m ln lm mn.symm
  have g := ready m n l mn lm.symm ln.symm
  have v : ratio B Y m n j i = -1 := by
    rw [← ratio_mul B Y flat m l n j i,reverse_ratio B Y flat sign l m,q,r,one_mul]
  have w : ratio B Y m n k i = -1 := by
    rw [← ratio_mul B Y flat m l n k i,reverse_ratio B Y flat sign l m,s,t,mul_one]
  simp only [reverse_ratio B Y flat sign m n,reverse_ratio B Y flat sign l n,
    reverse_ratio B Y flat sign l m,q,r,s,t,v,w] at e f g
  rw [total3 K hp' ab ij ik jk x0 y0 xy]
  exact independent h _ _ _ _ _ e f g

lemma conflict (h : 2 < p) {a b i j k x : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x0 : out i j k x)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (fail : ∀ r, placed (couple a b 1 B r) = 0) (l m : D) (lm : l ≠ m) :
    (W a b i j k x : K) ≠ 0 := by
  intro z
  have t := outside K h a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  have n : placed (grid a b i j (proj B Y l) (proj B Y m)) = 0 := by
    by_contra e
    obtain ⟨r,u⟩ := keep _ _ _ _ ab B _ _ nb (filter_proj _ _ by' l) (filter_proj _ _ by' m) e
    exact u (fail r)
  have q := moment h a b i j ab ij (g B Y l m) (diag _ _ _ _)
    (fun r => (rows B Y by' l m lm r).trans (flat l r))
    (fun r => by
      simp only [fun v => sym B Y m l r v]
      rw [rows B Y by' m l lm.symm,flat])
  unfold g at q
  rw [z,mul_zero] at t
  dsimp only at q
  rw [← split_W a b i j ab ij,n,mul_zero,← t,sub_zero,zero_mul,add_zero] at q
  have two := odd_ne K h
  have a0 := (mul_eq_zero.mp q.symm).resolve_left two
  rw [a0,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at t
  exact M_ne K h a b i j ab ij ((mul_eq_zero.mp t).resolve_left two)

end PrimeRota.Two
