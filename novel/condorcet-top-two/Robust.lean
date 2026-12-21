import Gain
namespace TopTwo
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def arc (i : Nat) (e : Ballot) := e.1 == i && e.2 == (i+1)%3

/-- For a triangle source count all its off-cycle ballots. For a five-side
source count ballots into the triangle or either of two further targets. -/
def rival (i j k : Nat) (e : Ballot) : Bool :=
  e.1 == i && (if i < 3 then e.2 != (i+1)%3 else
    decide (e.2 < 3) || e.2 == j || e.2 == k)

def Anchored (P : Profile) (a b : Nat) : Prop :=
  (∀ i < 3, a ≤ (P.filter (arc i)).length) ∧
  (∀ i < 8, ∀ j < 8, ∀ k < 8, (P.filter (rival i j k)).length ≤ b)

/-- A common multiset, with d ballots removed and u added. -/
def Edit (P Q : Profile) (d u : Nat) : Prop :=
  ∃ C D U : Profile, P.Perm (C ++ D) ∧ Q.Perm (C ++ U) ∧ D.length = d ∧ U.length = u

private theorem edit_bound {P Q : Profile} {d u : Nat} (e : Edit P Q d u)
    (f : Ballot → Bool) :
    (P.filter f).length ≤ (Q.filter f).length + d ∧
    (Q.filter f).length ≤ (P.filter f).length + u := by
  obtain ⟨C,D,U,hp,hq,hd,hu⟩ := e
  rw [(hp.filter f).length_eq,(hq.filter f).length_eq,List.filter_append,List.filter_append,
    List.length_append,List.length_append]
  have a : (D.filter f).length ≤ D.length := List.length_filter_le _ _
  have b : (U.filter f).length ≤ U.length := List.length_filter_le _ _
  omega

private theorem structure_table :
    schedule.all (fun p =>
      decide (challenger p.2 < 3) && hit p.2 ((challenger p.2 + 1)%3) &&
      (List.range 3).all (fun c => hit p.2 c || c == challenger p.2 ||
        !(hit p.2 ((c+1)%3)))) = true := by decide +kernel

private theorem count_sub (P : Profile) {f g : Ballot → Bool}
    (h : ∀ e, f e = true → g e = true) :
    (P.filter f).length ≤ (P.filter g).length := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x
    cases hf : f x <;> cases hg : g x <;>
      simp [List.filter_cons,hf,hg] at hx ⊢ <;> omega

private theorem cap {P Q : Profile} {a b d u : Nat}
    (h : Anchored P a b) (e : Edit P Q d u)
    (p : Nat × Committee) (hp : p ∈ schedule) :
    penalty Q p.2 ≤ b+d+u-a := by
  have hi := List.all_eq_true.mp structure_table p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hi
  have hm : p.2 ∈ triples 8 := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hs).1
  have bounds := (triples_spec 8 p.2.1 p.2.2.1 p.2.2.2).mp hm
  have low : a ≤ lost Q p.2 (challenger p.2) + d := by
    have hq : (Q.filter (arc (challenger p.2))).length ≤ lost Q p.2 (challenger p.2) := by
      apply count_sub
      intro x hx
      simp [arc] at hx
      simp [hx.1,hx.2,hi.1.2]
    have := h.1 _ hi.1.1
    have := (edit_bound e (arc (challenger p.2))).1
    omega
  have each (c : Nat) (hc : c ∈ outsiders 8 p.2) :
      lost Q p.2 c - lost Q p.2 (challenger p.2) ≤ b+d+u-a := by
    by_cases same : c = challenger p.2
    · rw [same,Nat.sub_self]; exact Nat.zero_le _
    simp [outsiders] at hc
    have up : lost Q p.2 c ≤ (Q.filter (rival c p.2.2.1 p.2.2.2)).length := by
      apply count_sub
      intro x hx
      simp only [Bool.and_eq_true,beq_iff_eq] at hx
      by_cases ch : c < 3
      · have miss := List.all_eq_true.mp hi.2 c (List.mem_range.mpr ch)
        simp [hc.2,same] at miss
        have ne : x.2 ≠ (c+1)%3 := by
          intro he
          have hitx := hx.2
          rw [he,miss] at hitx
          contradiction
        simp [rival,hx.1,ch,ne]
      · have hfirst : p.2.1 < 3 := by
          obtain ⟨s,hs,he⟩ := List.mem_map.mp hp
          have hm := (List.mem_filter.mp hs).2
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
          rw [← he]
          exact hm.1
        have hx' := hx.2
        simp [hit] at hx'
        simp [rival,hx.1,ch]
        omega
    have := h.2 c hc.1 p.2.2.1 (by omega) p.2.2.2 bounds.2.2
    have := (edit_bound e (rival c p.2.2.1 p.2.2.2)).2
    omega
  unfold penalty
  generalize hlist : outsiders 8 p.2 = l at *
  clear hlist
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons,List.foldr_cons]
    have h1 := each x (by simp)
    have h2 := ih (fun c h2 => each c (by simp [h2]))
    omega

private theorem weighted (l : List (Nat × Committee)) (f : Committee → Nat) (k : Nat)
    (h : ∀ p ∈ l, f p.2 ≤ k) : mass l f ≤ mass l (fun _ => 1) * k := by
  induction l with
  | nil => simp [mass]
  | cons x xs ih =>
    have hh := Nat.mul_le_mul_left x.1 (h x (by simp))
    have ht := ih (fun p hp => h p (by simp [hp]))
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul] at ht ⊢
    exact Nat.add_le_add hh ht

theorem robust {P Q : Profile} {a b d u : Nat} (hv : valid 8 Q = true)
    (h : Anchored P a b) (e : Edit P Q d u) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false →
      150*Q.length + bonus Q ≤ 285*(score Q S c + (b+d+u-a)) := by
  obtain ⟨S,hs,hS⟩ := unrestricted Q hv
  have hm := weighted schedule (penalty Q) _ (cap h e)
  rw [tally] at hm
  refine ⟨S,hs,?_⟩
  intro c hc ho
  rw [Nat.mul_add]
  exact Nat.le_trans (hS c hc ho) (Nat.add_le_add_left hm _)

theorem strict_crossing {P Q : Profile} {a b d u : Nat} (hv : valid 8 Q = true)
    (h : Anchored P a b) (e : Edit P Q d u) (margin : b+d+u ≤ a)
    (cross : 0 < (Q.filter forward).length ∨ 0 < (Q.filter back).length) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false → 10*Q.length < 19*score Q S c := by
  obtain ⟨S,hs,hS⟩ := robust hv h e
  refine ⟨S,hs,?_⟩
  intro c hc ho
  have := hS c hc ho
  unfold bonus at *
  omega
#print axioms robust
#print axioms strict_crossing
end TopTwo
