import Bounds
namespace TopTwo

def repeatVotes (P : Profile) (n : Nat) := (List.replicate n P).flatten

theorem repeat_length (P : Profile) (n : Nat) :
    (repeatVotes P n).length = n * P.length := by
  induction n with
  | zero => simp [repeatVotes]
  | succ n ih =>
    unfold repeatVotes at *
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repeat_score (P : Profile) (n : Nat) (S : Committee) (c : Nat) :
    score (repeatVotes P n) S c = n * score P S c := by
  induction n with
  | zero => simp [score,repeatVotes]
  | succ n ih =>
    unfold score repeatVotes at *
    rw [List.replicate_succ, List.flatten_cons, List.filter_append, List.length_append,
      ih, Nat.succ_mul, Nat.add_comm]

theorem repeat_valid {m : Nat} {P : Profile} (h : valid m P = true) (n : Nat) :
    valid m (repeatVotes P n) = true := by
  induction n with
  | zero => simp [valid,repeatVotes]
  | succ n ih =>
    unfold repeatVotes at *
    simp only [valid] at *
    rw [List.replicate_succ, List.flatten_cons, List.all_append, h, ih]
    rfl

/-- The 10/19 ceiling is attained as an obstruction for unbounded electorate sizes. -/
theorem ceiling (n : Nat) :
    ∃ P, valid 8 P = true ∧ P.length = 19*n ∧
    ∀ i j k, i < j → j < k → k < 8 →
      ∃ c < 8, hit (i,j,k) c = false ∧ 19 * score P (i,j,k) c ≤ 10 * P.length := by
  obtain ⟨hv,hl,hs⟩ := eight_upper
  refine ⟨repeatVotes eight n, repeat_valid hv n, ?_, ?_⟩
  · rw [repeat_length, hl, Nat.mul_comm]
  intro i j k hi hj hk
  obtain ⟨c,hc,hout,hb⟩ := hs i j k hi hj hk
  refine ⟨c,hc,hout,?_⟩
  rw [repeat_score, repeat_length, hl]
  have := Nat.mul_le_mul_left n hb
  omega

#print axioms ceiling
end TopTwo
