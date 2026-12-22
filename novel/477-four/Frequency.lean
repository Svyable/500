import Address
namespace Four

theorem frequency {n : Nat} {u : Seq} (t : Tree n u) (k m : Nat) (hm : 0 < m) :
    2*(m:Int)^2*((fast n u k).length - (3*m*2^(k+1):Nat) : Int) + (n:Int)*n ≤
      3*(n:Int) + (leaves n u).length * (n:Int)^2 := by
  let s := fast n u k
  let test := fun i => decide (reserve n u k i < (m:Int)^2)
  let a := s.filter test
  let b := s.filter fun i => !test i
  have d : s.Nodup := (nd n).filter _
  have good : a.length ≤ 3*m*2^(k+1) := by
    refine cheap (n:=n) (u:=u) hm a (d.filter _) ?_ ?_
    · exact fun i h => of_decide_eq_true (List.mem_filter.mp h).2
    · intro i h
      have p := (List.mem_filter.mp (List.mem_filter.mp h).1).2
      obtain ⟨j,l,r⟩ := List.any_eq_true.mp p
      exact ⟨j,l,eq_of_beq r⟩
  have sub : b ⊆ labels n := fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have hit := mono (s:=b) (f:=fun _ => (m:Int)^2) (g:=reserve n u k) (by
    intro i h
    have p := (List.mem_filter.mp h).2
    simp [test] at p
    exact p)
  rw [constSum] at hit
  have sum := Int.le_trans hit (subsetSum (f:=reserve n u k) (d.filter _) sub
    (fun i _ => nonneg n u k i))
  have len : a.length + b.length = s.length := partition s test
  have mul := Int.mul_le_mul_of_nonneg_left
    (show (s.length:Int) - (3*m*2^(k+1):Nat) ≤ b.length by omega) (Int.sq_nonneg (m:Int))
  have := totalReserve t k
  have := energy t
  unfold s at mul
  rw [Int.mul_assoc]
  omega

theorem fewLeaves {n u} (t : Chain n u) : (leaves n u).length ≤ 2 := by
  let s := labels n
  let p := fun i => u i == 0
  let a := s.filter p
  let b := s.filter fun i => !(p i)
  let c := s.filter fun i => (s.map u).contains i
  have da : a.Nodup := (nd n).filter _
  have db : b.Nodup := (nd n).filter _
  obtain ⟨r,l,hr⟩ := t.root
  have sub : a ⊆ [r,l] := by
    intro i h
    obtain ⟨h,e⟩ := List.mem_filter.mp h
    have z := hr _ h (eq_of_beq e)
    simp [z]
  have small : a.length ≤ 2 := da.length_le_of_subset sub
  have info (x) (h : x ∈ b) : x ∈ s ∧ u x ≠ 0 := by simpa [b,p] using h
  have inj : (b.map u).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ db
    intro i j a' b' ne eq
    exact ne (t.thin _ (info _ a').1 _ (info _ b').1 (info _ a').2 eq)
  have hit : b.map u ⊆ c := by
    intro x h
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,d⟩ := info i r
    exact List.mem_filter.mpr ⟨mem.mpr ⟨Nat.pos_of_ne_zero d,t.bound i e⟩,
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i,e,rfl⟩)⟩
  have le := inj.length_le_of_subset hit
  rw [List.length_map] at le
  have h : a.length+b.length=s.length := partition s p
  have g : c.length+(leaves n u).length=s.length := partition s (fun i => (s.map u).contains i)
  omega

/-- At least half the positive labels need more than k steps to return.
Here k is unrestricted, and either an endpoint or an internal vertex can be zero. -/
theorem half {n u} (t : Chain n u) (k : Nat)
    (big : 576 * (2^(k+1))^2 ≤ n) : 2*(fast n u k).length ≤ n := by
  let h : Nat := 2^(k+1)
  let m := n/(12*h)+1
  have pos : 0 < h := Nat.pow_pos (by decide)
  have l : 576*h^2 ≤ n := big
  have r := Nat.mod_lt n (show 0<12*h by omega)
  have g := Nat.mod_add_div n (12*h)
  have a : n < 12*h*m := by unfold m;rw [Nat.mul_succ];omega
  have b : 12*h*m ≤ n + 12*h := by unfold m;rw [Nat.mul_succ];omega
  have num : 4*n ≤ m^2 := by
    have mul := Nat.mul_le_mul_right n l
    have sq := Nat.mul_self_le_mul_self (Nat.le_of_lt a)
    have pp := Nat.mul_pos pos pos
    have q : 144*h^2*(4*n) ≤ 144*h^2*m^2 := by grind
    exact Nat.le_of_mul_le_mul_left q (by grind)
  have fee : 8*(3*m*h) + 3 ≤ 3*n := by
    have := Nat.mul_le_mul_left h (show 1≤h from pos)
    grind
  have test := frequency t.toTree k m (Nat.succ_pos _)
  have f := fewLeaves t
  have l2 : ((leaves n u).length:Int) * (n:Int)^2 ≤ 2*(n:Int)^2 :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.sq_nonneg _)
  have e : (n:Int)*(n:Int) = (n:Int)^2 := by grind
  let z := (fast n u k).length
  have bound : (z:Int) - (3*m*h:Nat) ≤ ((n:Int)+3)/8 := by
    by_cases d : z < 3*m*h
    · omega
    have p := Int.mul_le_mul_of_nonneg_right
      (show 4*(n:Int) ≤ (m:Int)^2 by rw [← Int.natCast_pow];omega)
      (show 0 ≤ (z:Int)-(3*m*h:Nat) by omega)
    change 2*(m:Int)^2*((z:Int)-(3*m*h:Nat)) + (n:Int)*n ≤ _ at test
    have pp : (n:Int)*(8*((z:Int)-(3*m*h:Nat))) ≤ (n:Int)*((n:Int)+3) := by grind
    have := Int.le_of_mul_le_mul_left pp (by have := Nat.mul_pos pos pos;grind)
    omega
  change 2*z ≤ n
  omega
#print axioms frequency
#print axioms half
end Four
