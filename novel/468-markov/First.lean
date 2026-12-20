import Slope

namespace Markov

private theorem pigeon (m : Nat) (f : Nat → Nat) (bound : ∀ i, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  apply Classical.byContradiction
  intro bad
  have nd : ((List.range (m+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj lt e
    exact bad ⟨i,j,lt,Nat.le_of_lt_succ (List.mem_range.mp hj),e⟩
  have sub : ((List.range (m+1)).map f) ⊆ List.range m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bound i)
  have := nd.length_le_of_subset sub
  simp at this
  omega

def Hit (m : Nat) (t : Int) (v : Nat) (u : Int) : Prop :=
  0 < v ∧ v ≤ m ∧ -(m:Int) < u ∧ u < m ∧ (m:Int)*m ∣ t*v-u

def First (m : Nat) (t : Int) (v : Nat) (u : Int) : Prop :=
  Hit m t v u ∧ ∀ w z, Hit m t w z → v ≤ w

private theorem hit_exists {m : Nat} (hm : 2 ≤ m) (t : Int) :
    ∃ v u, Hit m t v u := by
  let M := (m:Int)*m
  have mp : (0:Int) < m := by omega
  have pos : 0 < M := Int.mul_pos mp mp
  let r := fun i : Nat => t*i % M
  have nn (i) : 0 ≤ r i := Int.emod_nonneg _ (by omega)
  have sm (i) : (r i).toNat < m*m := by
    have hi : r i < M := Int.emod_lt_of_pos _ pos
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (nn i),Int.natCast_mul]
    exact hi
  obtain ⟨i,j,ij,jm,e⟩ := pigeon m (fun i => (r i).toNat/m)
    (fun i => (Nat.div_lt_iff_lt_mul (by omega)).mpr (sm i))
  have hi := Nat.mod_add_div (r i).toNat m
  have hj := Nat.mod_add_div (r j).toNat m
  have := Nat.mod_lt (r i).toNat (show 0 < m by omega)
  have := Nat.mod_lt (r j).toNat (show 0 < m by omega)
  rw [e] at hi
  have := nn i
  have := nn j
  refine ⟨j-i,r j-r i,by omega,by omega,by omega,by omega,?_⟩
  refine ⟨(t*j)/M-(t*i)/M,?_⟩
  rw [Int.ofNat_sub (Nat.le_of_lt ij)]
  have := Int.emod_add_mul_ediv (t*i) M
  have := Int.emod_add_mul_ediv (t*j) M
  unfold r M at *
  grind

theorem first_exists {m : Nat} (hm : 2 ≤ m) (t : Int) :
    ∃ v u, First m t v u := by
  suffices aux : ∀ n, (∃ v u, v ≤ n ∧ Hit m t v u) → ∃ v u, First m t v u by
    obtain ⟨v,u,h⟩ := hit_exists hm t
    exact aux v ⟨v,u,Nat.le_refl _,h⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨v,u,le,h⟩
    have := h.1
    omega
  | succ n ih =>
    intro h
    by_cases prev : ∃ v u, v ≤ n ∧ Hit m t v u
    · exact ih prev
    obtain ⟨v,u,le,hv⟩ := h
    refine ⟨v,u,hv,?_⟩
    intro w z hw
    apply Nat.le_of_not_gt
    intro bad
    exact prev ⟨w,z,by omega,hw⟩

theorem hit_ray {m a b v : Nat} {t u : Int} (h : Hit m t v u) (s : Short a b m t) :
    u*a = (v:Int)*b := by
  obtain ⟨vp,vm,lo,hi,rel⟩ := h
  obtain ⟨ha,ab,cap,eq⟩ := s
  have := Nat.mul_le_mul_right b ha
  have sum : (a:Int)+b ≤ m := by grind
  have mul := Int.mul_le_mul_of_nonneg_left sum (show (0:Int) ≤ m by omega)
  have := Int.mul_lt_mul_of_pos_right lo (show (0:Int) < a by omega)
  have := Int.mul_lt_mul_of_pos_right hi (show (0:Int) < a by omega)
  have := Int.mul_le_mul_of_nonneg_right (show (v:Int) ≤ m by omega) (show (0:Int) ≤ b by omega)
  have := Int.mul_pos (show (0:Int) < v by omega) (show (0:Int) < b by omega)
  have dv : (m:Int)*m ∣ u*a-(v:Int)*b := by
    rw [show u*a-(v:Int)*b = (t*a-b)*v-(t*v-u)*a by grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left eq) (Int.dvd_mul_of_dvd_left rel)
  rcases Int.lt_trichotomy (u*a) ((v:Int)*b) with lt|e|gt
  · have := Int.le_of_dvd (show 0 < -(u*a-(v:Int)*b) by omega) (Int.dvd_neg.mpr dv)
    grind
  · exact e
  · have := Int.le_of_dvd (show 0 < u*a-(v:Int)*b by omega) dv
    grind

theorem first_test {m v : Nat} {t u : Int} (hm : 2 ≤ m) (r : Root m t)
    (first : First m t v u) :
    Active m t ↔ (v:Int) ≤ u ∧ 2*v*u ≤ (m:Int) := by
  obtain ⟨hit,least⟩ := first
  have vp := hit.1
  have rel := hit.2.2.2.2
  rw [active_iff hm]
  constructor
  · rintro ⟨_,a,b,s⟩
    have ray := hit_ray hit s
    obtain ⟨ha,ab,cap,eq⟩ := s
    have := Nat.mul_le_mul_right b ha
    have bm : b < m := by grind
    have va := least a b ⟨ha,by omega,by omega,by omega,eq⟩
    have bot : (v:Int) ≤ u := by
      apply Int.le_of_not_gt
      intro bad
      have := Int.mul_lt_mul_of_pos_right bad (show (0:Int) < a by omega)
      have := Int.mul_le_mul_of_nonneg_left (show (a:Int) ≤ b by omega) (show (0:Int) ≤ v by omega)
      grind
    have top : u ≤ b := by
      apply Int.le_of_not_gt
      intro bad
      have := Int.mul_lt_mul_of_pos_right bad (show (0:Int) < a by omega)
      have := Int.mul_le_mul_of_nonneg_right (show (v:Int) ≤ a by omega) (show (0:Int) ≤ b by omega)
      grind
    have := Int.mul_le_mul (show (v:Int) ≤ a by omega) top (by omega) (by omega)
    exact ⟨bot,by grind⟩
  · rintro ⟨lo,hi⟩
    refine ⟨r,v,u.toNat,vp,by omega,?_,?_⟩
    · apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
      exact hi
    · rwa [Int.toNat_of_nonneg (by omega)]

def Pass (m : Nat) (t : Int) : Prop :=
  Root m t ∧ ∃ v u, First m t v u ∧ (v:Int) ≤ u ∧ 2*v*u ≤ (m:Int)

theorem pass_iff {m : Nat} (hm : 2 ≤ m) (t : Int) : Pass m t ↔ Active m t := by
  constructor
  · rintro ⟨r,v,u,h,ok⟩
    exact (first_test hm r h).mpr ok
  · intro active
    obtain ⟨v,u,h⟩ := first_exists hm t
    exact ⟨active.1,v,u,h,(first_test hm active.1 h).mp active⟩

theorem first_hit_reduction :
    (∀ m a b c d, Triple a b m → Triple c d m → a = c ∧ b = d) ↔
    (∀ m : Nat, 2 ≤ m → ∀ t u, Pass m t → Pass m u → (m:Int)*m ∣ t-u) := by
  constructor
  · intro h m hm t u ht hu
    exact (uniqueness_iff hm).mp (h m) t u ((pass_iff hm t).mp ht) ((pass_iff hm u).mp hu)
  · intro h m
    by_cases hm : 2 ≤ m
    · exact (uniqueness_iff hm).mpr (fun t u ht hu =>
        h m hm t u ((pass_iff hm t).mpr ht) ((pass_iff hm u).mpr hu))
    intro a b c d x y
    obtain ⟨_,_,_,_⟩ := x
    obtain ⟨_,_,_,_⟩ := y
    omega

end Markov
