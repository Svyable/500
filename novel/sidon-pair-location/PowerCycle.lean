import CycleRepair

/-! # All cycle lengths are realized by strong Sidon insertion

For k >= 2, insert x=2^k into the set with old labels x-2^i
(0 <= i <= k) and 2*x-1. The exact mixed graph is a single
directed cycle of length k+1. Its full insertion budget is sharp.
-/
set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair.PowerCycle
open SidonPairLocation SidonInsertionRepair

def candidate (k : Nat) : Nat := 2^k
def point (k i : Nat) : Nat := candidate k - 2^i
def tip (k : Nat) : Nat := candidate k + candidate k - 1
def seed (k : Nat) : List Nat :=
  tip k :: (List.range (k+1)).map (point k)

private theorem pow_le {i k : Nat} (h : i ≤ k) : (2:Nat)^i ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow_lt {i k : Nat} (h : i < k) : (2:Nat)^i < 2^k :=
  Nat.pow_lt_pow_right (by decide) h

private theorem pow_inj {i j : Nat} (h : (2:Nat)^i = 2^j) : i = j :=
  (Nat.pow_right_inj (by decide : 1 < (2:Nat))).mp h

private theorem four_le (k : Nat) (hk : 2 ≤ k) : 4 ≤ candidate k :=
  pow_le hk

theorem ordered_power_sums (i j u v : Nat) (hij : i ≤ j) (huv : u ≤ v)
    (he : (2:Nat)^i+2^j = 2^u+2^v) : i=u ∧ j=v := by
  have hjv : j=v := by
    rcases Nat.lt_trichotomy j v with h | h | h
    · have h₁ := pow_le hij
      have h₂ : (2:Nat)^(j+1) ≤ 2^v := pow_le (by omega)
      rw [Nat.two_pow_succ] at h₂
      have h₃ := Nat.two_pow_pos u
      omega
    · exact h
    · have h₁ := pow_le huv
      have h₂ : (2:Nat)^(v+1) ≤ 2^j := pow_le (by omega)
      rw [Nat.two_pow_succ] at h₂
      have h₃ := Nat.two_pow_pos i
      omega
  rw [hjv] at he
  exact ⟨pow_inj (by omega),hjv⟩

theorem point_balance (k i : Nat) (hi : i ≤ k) :
    point k i + 2^i = candidate k :=
  Nat.sub_add_cancel (pow_le hi)

theorem point_lt (k i : Nat) (hi : i ≤ k) : point k i < candidate k := by
  have h := point_balance k i hi
  have hp := Nat.two_pow_pos i
  omega

theorem tip_gt (k : Nat) (hk : 2 ≤ k) : candidate k < tip k := by
  have h := four_le k hk
  unfold tip
  omega

theorem mem_seed (k a : Nat) :
    a ∈ seed k ↔ a = tip k ∨ ∃ i, i ≤ k ∧ a = point k i := by
  simp only [seed,List.mem_cons,List.mem_map,List.mem_range]
  constructor
  · rintro (h | ⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,he.symm⟩
  · rintro (h | ⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,he.symm⟩

theorem point_mem (k i : Nat) (hi : i ≤ k) : point k i ∈ seed k :=
  (mem_seed _ _).mpr (Or.inr ⟨i,hi,rfl⟩)

theorem tip_mem (k : Nat) : tip k ∈ seed k :=
  (mem_seed _ _).mpr (Or.inl rfl)

private theorem mem_low (k a : Nat) (ha : a ∈ seed k) (hne : a ≠ tip k) :
    ∃ i, i ≤ k ∧ a = point k i :=
  ((mem_seed _ _).mp ha).resolve_left hne

private theorem low_bound (k a : Nat) (ha : a ∈ seed k) (hne : a ≠ tip k) :
    a < candidate k := by
  obtain ⟨i,hi,he⟩ := mem_low k a ha hne
  rw [he]
  exact point_lt k i hi

private theorem seed_upper (k a : Nat) (hk : 2 ≤ k) (ha : a ∈ seed k) :
    a ≤ tip k := by
  by_cases h : a = tip k
  · omega
  · have hb := low_bound k a ha h
    have ht := tip_gt k hk
    omega

theorem seed_avoids_candidate (k : Nat) (hk : 2 ≤ k) :
    candidate k ∉ seed k := by
  intro h
  rcases (mem_seed _ _).mp h with he | ⟨i,hi,he⟩
  · have ht := tip_gt k hk
    omega
  · have hl := point_lt k i hi
    omega

private theorem ordered_seed_sums (k : Nat) (hk : 2 ≤ k)
    (a b c d : Nat) (ha : a ∈ seed k) (hb : b ∈ seed k)
    (hc : c ∈ seed k) (hd : d ∈ seed k)
    (hab : a ≤ b) (hcd : c ≤ d) (he : a+b=c+d) :
    a=c ∧ b=d := by
  have htip := tip_gt k hk
  have ht : tip k = candidate k + candidate k - 1 := rfl
  by_cases hbH : b = tip k
  · by_cases hdH : d = tip k
    · omega
    · have hdl := low_bound k d hd hdH
      omega
  · by_cases hdH : d = tip k
    · have hbl := low_bound k b hb hbH
      omega
    · have hbl := low_bound k b hb hbH
      have hdl := low_bound k d hd hdH
      have haH : a ≠ tip k := by omega
      have hcH : c ≠ tip k := by omega
      obtain ⟨i,hi,ea⟩ := mem_low k a ha haH
      obtain ⟨j,hj,eb⟩ := mem_low k b hb hbH
      obtain ⟨u,hu,ec⟩ := mem_low k c hc hcH
      obtain ⟨v,hv,ed⟩ := mem_low k d hd hdH
      have h₁ := point_balance k i hi
      have h₂ := point_balance k j hj
      have h₃ := point_balance k u hu
      have h₄ := point_balance k v hv
      have hji : j ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp (by omega)
      have hvu : v ≤ u := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp (by omega)
      obtain ⟨hij,hiu⟩ := ordered_power_sums j i v u hji hvu (by omega)
      rw [hiu] at ea
      rw [hij] at eb
      omega

theorem seed_sidon (k : Nat) (hk : 2 ≤ k) : IsSidon (seed k) := by
  intro a ha b hb c hc d hd he
  by_cases hab : a ≤ b
  · by_cases hcd : c ≤ d
    · exact Or.inl (ordered_seed_sums k hk a b c d ha hb hc hd hab hcd he)
    · exact Or.inr (ordered_seed_sums k hk a b d c ha hb hd hc hab (by omega) (by omega))
  · by_cases hcd : c ≤ d
    · obtain ⟨h₁,h₂⟩ := ordered_seed_sums k hk b a c d hb ha hc hd
        (by omega) hcd (by omega)
      exact Or.inr ⟨h₂,h₁⟩
    · obtain ⟨h₁,h₂⟩ := ordered_seed_sums k hk b a d c hb ha hd hc
        (by omega) (by omega) (by omega)
      exact Or.inl ⟨h₂,h₁⟩

def vertex (k : Nat) : Nat → Triple
  | 0 => ⟨point k 0, point k k, tip k⟩
  | i+1 => ⟨point k (i+1), point k i, point k i⟩

def orderedCycle (k : Nat) : List Triple :=
  (List.range (k+1)).map (vertex k)

theorem vertex_head (k i : Nat) : (vertex k i).head = point k i := by
  cases i <;> rfl

theorem vertex_valid (k i : Nat) (hk : 2 ≤ k) (hi : i ≤ k) :
    Valid (seed k) (candidate k) (vertex k i) := by
  cases i with
  | zero =>
    have h₁ := point_balance k 0 (by omega)
    have h₂ := point_balance k k (by omega)
    have ht := four_le k hk
    have htip : tip k = candidate k + candidate k - 1 := rfl
    change point k 0 ∈ seed k ∧ point k k ∈ seed k ∧ tip k ∈ seed k ∧
      point k k ≤ tip k ∧ candidate k+point k 0=point k k+tip k
    refine ⟨point_mem k 0 (by omega),point_mem k k (by omega),tip_mem k,by omega,?_⟩
    change point k 0 + 1 = candidate k at h₁
    omega
  | succ i =>
    have h₁ := point_balance k i (by omega)
    have h₂ := point_balance k (i+1) hi
    have he := Nat.two_pow_succ i
    change point k (i+1) ∈ seed k ∧ point k i ∈ seed k ∧ point k i ∈ seed k ∧
      point k i ≤ point k i ∧ candidate k+point k (i+1)=point k i+point k i
    exact ⟨point_mem k (i+1) hi,point_mem k i (by omega),point_mem k i (by omega),Nat.le_refl _,by omega⟩

private theorem no_tip_head (k : Nat) (hk : 2 ≤ k) (p : Triple)
    (hp : Valid (seed k) (candidate k) p) : p.head ≠ tip k := by
  intro he
  have hs := hp.2.2.2.2
  rw [he] at hs
  have hu := seed_upper k p.hi hk hp.2.2.1
  have hv := seed_upper k p.lo hk hp.2.1
  have ht := tip_gt k hk
  by_cases h : p.lo = tip k
  · by_cases h' : p.hi = tip k
    · omega
    · have hl := low_bound k p.hi hp.2.2.1 h'
      omega
  · have hl := low_bound k p.lo hp.2.1 h
    omega

theorem ordered_cycle_nodup (k : Nat) : (orderedCycle k).Nodup := by
  unfold orderedCycle
  apply nodup_map_inj _ List.nodup_range
  intro i hi j hj he
  have hii := List.mem_range.mp hi
  have hjj := List.mem_range.mp hj
  have hh := congrArg Triple.head he
  rw [vertex_head,vertex_head] at hh
  have hb₁ := point_balance k i (by omega)
  have hb₂ := point_balance k j (by omega)
  exact pow_inj (by omega)

theorem collision_cycle_perm (k : Nat) (hk : 2 ≤ k) :
    (collisions (seed k) (candidate k)).Perm (orderedCycle k) := by
  apply (List.perm_ext_iff_of_nodup (collisions_nodup _ _) (ordered_cycle_nodup k)).mpr
  intro p
  constructor
  · intro hp
    have hv := (mem_collisions _ _ _).mp hp
    obtain ⟨i,hi,he⟩ := mem_low k p.head hv.1 (no_tip_head k hk p hv)
    have hq := vertex_valid k i hk hi
    have heq : p = vertex k i := head_unique (seed_sidon k hk) hv hq
      (by rw [vertex_head]; exact he)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),heq.symm⟩
  · intro hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (mem_collisions _ _ _).mpr (vertex_valid k i hk (by
      have h := List.mem_range.mp hi
      omega))

theorem cycle_forward_succ (k i : Nat) :
    Forward (vertex k i) (vertex k (i+1)) := by
  left
  change point k i = (vertex k i).head
  rw [vertex_head]

theorem cycle_forward_close (k : Nat) :
    Forward (vertex k k) (vertex k 0) := by
  left
  change point k k = (vertex k k).head
  rw [vertex_head]

theorem cycle_length (k : Nat) (hk : 2 ≤ k) :
    (collisions (seed k) (candidate k)).length = k+1 := by
  have h := (collision_cycle_perm k hk).length_eq
  rw [h]
  simp [orderedCycle]

private theorem point_not_one (k i : Nat) (hk : 2 ≤ k) (hi : i ≤ k) :
    point k i ≠ 1 := by
  by_cases he : i=k
  · subst i
    simp [point,candidate]
  · have h₁ : (2:Nat)^i ≤ 2^(k-1) := pow_le (by omega)
    have h₂ : (2:Nat) ≤ 2^(k-1) := pow_le (i := 1) (by omega)
    have h₃ := Nat.two_pow_succ (k-1)
    rw [show k-1+1=k by omega] at h₃
    have h₄ := point_balance k i hi
    unfold candidate at h₄
    omega

theorem no_midpoint (k : Nat) (hk : 2 ≤ k) :
    ∀ a ∈ seed k, ∀ b ∈ seed k, candidate k+candidate k ≠ a+b := by
  intro a ha b hb he
  have ht := tip_gt k hk
  have htip : tip k = candidate k+candidate k-1 := rfl
  have hx := four_le k hk
  rcases (mem_seed _ _).mp ha with h₁ | ⟨i,hi,h₁⟩
  · rcases (mem_seed _ _).mp hb with h₂ | ⟨j,hj,h₂⟩
    · omega
    · have hno := point_not_one k j hk hj
      omega
  · rcases (mem_seed _ _).mp hb with h₂ | ⟨j,hj,h₂⟩
    · have hno := point_not_one k i hk hi
      omega
    · have h₃ := point_lt k i hi
      have h₄ := point_lt k j hj
      omega

/-- Alternating heads cover the entire directed cycle. -/
def repair (k : Nat) : List Nat :=
  (List.range (k/2+1)).map (fun i => point k (2*i))

theorem repair_length (k : Nat) : (repair k).length = k/2+1 := by
  simp [repair]

theorem repair_covers (k : Nat) (hk : 2 ≤ k) :
    Covers (repair k) (collisions (seed k) (candidate k)) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((collision_cycle_perm k hk).mem_iff.mp hp)
  have hbound := List.mem_range.mp hi
  have hv : point k (2*(i/2)) ∈ repair k := List.mem_map.mpr
    ⟨i/2,List.mem_range.mpr (by omega),rfl⟩
  by_cases h : i%2=0
  · have he : 2*(i/2)=i := by omega
    rw [he] at hv
    exact ⟨point k i,hv,Or.inl (vertex_head k i)⟩
  · refine ⟨point k (2*(i/2)),hv,?_⟩
    have he : i=2*(i/2)+1 := by omega
    have hf : Forward (vertex k (2*(i/2))) (vertex k i) := by
      rw [he]
      exact cycle_forward_succ k (2*(i/2))
    rw [vertex_head] at hf
    exact Or.inr hf

/-- Sharp full-insertion budget, including the absence of a midpoint.
For k>=2, this realizes the exact cost ceil((k+1)/2). -/
theorem full_insertion_budget (k b : Nat) (hk : 2 ≤ k) :
    (∃ D : List Nat, D.length ≤ b ∧
      IsSidon (candidate k :: remaining (seed k) D)) ↔ k/2+1 ≤ b := by
  constructor
  · rintro ⟨D,hD,hs⟩
    have h := insertion_deletion_lower_bound (seed_sidon k hk)
      (seed_avoids_candidate k hk) hs
    rw [cycle_length k hk] at h
    omega
  · intro h
    refine ⟨repair k,by rw [repair_length]; exact h,?_⟩
    apply (insertion_iff_covers (seed_sidon k hk) (seed_avoids_candidate k hk)).mpr
    exact ⟨repair_covers k hk,fun a ha b hb he => (no_midpoint k hk a ha b hb he).elim⟩

#print axioms ordered_power_sums
#print axioms seed_sidon
#print axioms vertex_valid
#print axioms collision_cycle_perm
#print axioms cycle_forward_succ
#print axioms cycle_forward_close
#print axioms cycle_length
#print axioms no_midpoint
#print axioms repair_covers
#print axioms full_insertion_budget

end SidonInsertionRepair.PowerCycle
