import Decode

namespace Markov

private theorem rootExact (n : Nat) : Nat.sqrt (n*n) = n := by
  have lo := Nat.sqrt_le (n*n)
  have hi := Nat.lt_succ_sqrt (n*n)
  rcases Nat.lt_trichotomy (Nat.sqrt (n*n)) n with h|h|h
  · have := Nat.mul_le_mul h h
    omega
  · exact h
  · have := Nat.mul_self_lt_mul_self h
    omega

/-- Recover the second coordinate from the first and the radius. -/
def mate (m H u : Int) : Int :=
  (↑(Nat.sqrt (delta m*(u*u)+4*H*H).toNat)-3*m*u)/2

theorem mate_exact {m H u v : Int} (hm : 2 ≤ m) (hu : 0 < u) (hv : 0 < v)
    (h : N m u v=H*H) : mate m H u = v := by
  have pos : 0 ≤ code m u v := by
    have := Int.mul_pos (show 0 < m by omega) hu
    unfold code
    grind
  have sq : delta m*(u*u)+4*H*H = code m u v * code m u v := by
    unfold code delta
    unfold N at h
    grind
  unfold mate
  rw [sq,Int.toNat_mul pos pos,rootExact,Int.toNat_of_nonneg pos]
  unfold code
  omega

private theorem bound {m A B z w u v : Int} (hm : 2 ≤ m)
    (ab : A*B=m*m) (hz : 0 < z) (hw : 0 < w) (g : N m z w=A*A)
    (hu : 0 < u) (hv : 0 < v) (uv : u ≤ v) (h : N m u v=B*B) :
    0 < 4*code m u v ∧ 4*(code m u v+m*m) < delta m := by
  have mp : 0 < m := by omega
  have mm := Int.mul_pos mp mp
  have ma : 3*m < A*A := by
    have := Int.mul_pos hz hw
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z*w by omega) (Int.le_of_lt mp)
    have := Int.mul_pos hz hz
    have := Int.mul_pos hw hw
    unfold N at g
    grind
  have mb : 3*m*(u*v) ≤ B*B := by
    have := Int.mul_pos hu hu
    have := Int.mul_pos hv hv
    unfold N at h
    grind
  have key : 9*(u*v) < m*m := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt mm)
    have := Int.mul_lt_mul_of_pos_right ma (show 0 < 3*m*(u*v) by have := Int.mul_pos mp (Int.mul_pos hu hv); grind)
    have := Int.mul_le_mul_of_nonneg_left mb (show 0 ≤ A*A by omega)
    rw [show m*m*(m*m)=A*A*(B*B) by rw [← ab]; grind]
    grind
  have small : 3*u < m := by
    have := Int.mul_le_mul_of_nonneg_left uv (Int.le_of_lt hu)
    apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_self_le_mul_self (Int.le_of_lt mp) bad
    grind
  have := Int.mul_le_mul_of_nonneg_left (show 3*u ≤ m-1 by omega) (Int.le_of_lt mp)
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (Int.le_of_lt hv)
  have := Int.mul_pos mp hu
  have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 2) hm
  unfold code delta
  grind

def reversePair (m B z w : Int) : Int × Int :=
  let r := residue m B z w
  let u : Int := ↑(Nat.sqrt ((r*r-64*B*B)/(16*delta m)).toNat)
  (u, (r-12*m*u)/8)

theorem reverse_exact {m A B z w u v p : Int} (hm : 2 ≤ m)
    (ab : A*B=m*m) (hz : 0 < z) (hw : 0 < w) (g : N m z w=A*A)
    (hu : 0 < u) (hv : 0 < v) (uv : u ≤ v) (h : N m u v=B*B)
    (eq : A*code m u v+B*code m z w=delta m*p) :
    reversePair m B z w = (u,v) := by
  obtain ⟨pos,lt⟩ := bound hm ab hz hw g hu hv uv h
  have := Int.mul_pos (by omega : 0 < m) (by omega : 0 < m)
  have id : -(9*B*B*code m z w) = 4*code m u v + delta m*(code m u v-9*B*p) := by
    have := congrArg (fun t => 9*B*t) eq
    have := congrArg (fun t => 9*t*code m u v) ab
    unfold delta at *
    grind
  have r : residue m B z w = 4*code m u v := by
    unfold residue
    rw [id,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  have sq : 4*code m u v*(4*code m u v)-64*B*B=16*delta m*(u*u) := by
    unfold code delta
    unfold N at h
    grind
  simp only [reversePair,r,sq,Int.mul_ediv_cancel_left _ (show 16*delta m ≠ 0 by omega),
    Int.toNat_mul (Int.le_of_lt hu) (Int.le_of_lt hu),rootExact,Int.toNat_of_nonneg (Int.le_of_lt hu)]
  unfold code
  rw [show 4*(3*m*u+2*v)-12*m*u=8*v by grind,Int.mul_ediv_cancel_left _ (by decide : (8:Int) ≠ 0)]

def Link (m A B u v z w : Int) : Prop :=
  Aligned m (A*v) (A*u) (B*z) (B*w) ∨ Aligned m (B*w) (B*z) (A*u) (A*v)

private theorem lines {m A B u v z w : Int} (al : Link m A B u v z w) :
    (∃ p, A*code m u v+B*code m z w=delta m*p) ∧
    (∃ q, A*code m v u+B*code m w z=delta m*q) := by
  have aux : ∀ p q : Int, 3*m*p-2*q=A*u+B*z → 3*m*q-2*p=B*w+A*v →
      A*code m u v+B*code m z w=delta m*p ∧ A*code m v u+B*code m w z=delta m*q := by
    intro p q e f
    have := congrArg (fun t => 3*m*t) e
    have := congrArg (fun t => 3*m*t) f
    unfold code delta
    grind
  rcases al with l|r
  · obtain ⟨_,_,_,e,f,_⟩ := l
    exact ⟨⟨_,(aux _ _ e f).1⟩,⟨_,(aux _ _ e f).2⟩⟩
  · obtain ⟨_,_,_,e,f,_⟩ := r
    replace e := e.trans (Int.add_comm _ _)
    replace f := f.trans (Int.add_comm _ _)
    exact ⟨⟨_,(aux _ _ e f).1⟩,⟨_,(aux _ _ e f).2⟩⟩

private theorem flip (m x y : Int) : N m x y=N m y x := by unfold N; grind

/-- Try both orders of the smaller norm pair. Once u ≤ v is fixed,
the only further choice is simultaneous reversal. -/
def Test (m A B z w : Int) : Prop :=
  let (u,v) := reversePair m B z w
  0 < z ∧ 0 < w ∧ N m z w=A*A ∧ 0 < u ∧ u ≤ v ∧ N m u v=B*B ∧
    (Link m A B u v z w ∨ Link m A B v u w z)

def Seed (m A B t : Int) : Prop :=
  0 < t ∧ 3*t*t < m ∧ (3*m+2)*(t*t) ≤ A*A ∧
    (Test m A B t (mate m A t) ∨ Test m A B (mate m A t) t)

def Scan (m : Int) : Prop :=
  ∃ A t : Int, 0 < A ∧ A < m ∧ A ∣ m*m ∧ Seed m A (m*m/A) t

theorem seedOfTest {m A B z w : Int} (hm : 2 ≤ m) (ha : 0 < A) (small : A < m)
    (hz : 0 < z) (hw : 0 < w) (g : N m z w=A*A)
    (test : Test m A B z w ∨ Test m A B w z) : ∃ t, Seed m A B t := by
  have aux : ∀ t s : Int, 0 < t → t ≤ s → N m t s=A*A →
      (Test m A B t s ∨ Test m A B s t) → ∃ t, Seed m A B t := by
    intro t s ht ts n pass
    have lo : (3*m+2)*(t*t) ≤ A*A := by
      have := Int.mul_self_le_mul_self (Int.le_of_lt ht) ts
      have := Int.mul_le_mul_of_nonneg_left ts (Int.le_of_lt (Int.mul_pos (by omega : 0 < m) ht))
      unfold N at n
      grind
    have lim : 3*t*t < m := by
      apply Int.lt_of_mul_lt_mul_left _ (by omega : 0 ≤ m)
      have := Int.mul_lt_mul_of_pos_left small ha
      have := Int.mul_lt_mul_of_pos_right small (show 0 < m by omega)
      have := Int.mul_pos ht ht
      grind
    refine ⟨t,ht,lim,lo,?_⟩
    rw [mate_exact hm ht (by omega) n]
    exact pass
  rcases Int.le_total z w with le|le
  · exact aux z w hz le g test
  · exact aux w z hw le ((flip _ _ _).trans g) test.symm

theorem scan_iff_paired {m : Int} (hm : 2 ≤ m) : Scan m ↔ Paired m := by
  constructor
  · rintro ⟨A,t,ha,_,⟨B,ab⟩,_,_,_,tests⟩
    have hb := Int.pos_of_mul_pos_right (show 0 < A*B by rw [← ab]; exact Int.mul_pos (by omega) (by omega)) ha
    rw [ab,Int.mul_ediv_cancel_left _ (by omega)] at tests
    have build : ∀ u v z w : Int, 0 < u → 0 < v → 0 < z → 0 < w →
        N m u v=B*B → N m z w=A*A → Link m A B u v z w → Paired m := by
      rintro u v z w hu hv hz hw h g (l|r)
      · exact ⟨A,B,v,u,z,w,ha,hb,ab.symm,hv,hu,hz,hw,(flip _ _ _).trans h,g,l⟩
      · exact ⟨B,A,w,z,u,v,hb,ha,by rw [Int.mul_comm,← ab],hw,hz,hu,hv,(flip _ _ _).trans g,h,r⟩
    have useTest : ∀ z w, Test m A B z w → Paired m := by
      intro z w e
      obtain ⟨u,v,eq⟩ : ∃ u v, reversePair m B z w=(u,v) := ⟨_,_,rfl⟩
      unfold Test at e
      rw [eq] at e
      obtain ⟨hz,hw,g,hu,le,h,l|r⟩ := e
      · exact build u v z w hu (by omega) hz hw h g l
      · exact build v u w z (by omega) hu hw hz ((flip _ _ _).trans h) ((flip _ _ _).trans g) r
    exact tests.elim (useTest _ _) (useTest _ _)
  · intro pair
    obtain ⟨A,B,u,v,ha,small,ab,hu,hv,h,rest⟩ := (single_iff_paired hm).mpr pair
    obtain ⟨z,w,eq⟩ : ∃ z w, decode m A u v=(z,w) := ⟨_,_,rfl⟩
    rw [eq] at rest
    obtain ⟨hz,hw,g,al⟩ := rest
    obtain ⟨⟨p,e⟩,⟨q,f⟩⟩ := lines (show Link m A B u v z w from al)
    suffices seeds : ∃ t, Seed m A B t by
      obtain ⟨t,pass⟩ := seeds
      refine ⟨A,t,ha,small,⟨B,ab.symm⟩,?_⟩
      rw [← ab,Int.mul_ediv_cancel_left _ (by omega)]
      exact pass
    apply seedOfTest hm ha small hz hw g
    rcases Int.le_total u v with le|le
    · left
      unfold Test
      rw [reverse_exact hm ab hz hw g hu hv le h e]
      exact ⟨hz,hw,g,hu,le,h,.inl al⟩
    · right
      have g' := (flip m w z).trans g
      have h' := (flip m v u).trans h
      unfold Test
      rw [reverse_exact hm ab hw hz g' hv hu le h' f]
      exact ⟨hw,hz,g',hv,le,h',.inr al⟩

theorem scan_iff_collision {m : Nat} (hm : 2 ≤ m) :
    Scan m ↔ ∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d) :=
  (scan_iff_paired (by omega)).trans (paired_iff_collision hm)

theorem scan_iff_two_pass {m : Nat} (hm : 2 ≤ m) :
    Scan m ↔ ∃ t u, Pass m t ∧ Pass m u ∧ ¬(m:Int)*m ∣ t-u :=
  (scan_iff_paired (by omega)).trans (paired_iff_two_pass hm)

/-- Even one integral inverse coordinate on the u ≤ v side is impossible
when the two radii form a divisibility chain. -/
theorem chain_impossible {m A B z w u v p : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (ab : A*B=m*m) (chain : A ∣ B)
    (hz : 0 < z) (hw : 0 < w) (g : N m z w=A*A)
    (hu : 0 < u) (hv : 0 < v) (uv : u ≤ v) (h : N m u v=B*B)
    (eq : A*code m u v+B*code m z w=delta m*p) : False := by
  obtain ⟨pos,lt⟩ := bound hm ab hz hw g hu hv uv h
  obtain ⟨k,bk⟩ := chain
  have hb := Int.pos_of_mul_pos_right (show 0 < A*B by rw [ab]; exact Int.mul_pos (by omega) (by omega)) ha
  have hk := Int.pos_of_mul_pos_right (show 0 < A*k by omega) ha
  have win : 0 < code m z w ∧ code m z w ≤ A*A := by
    have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 0) (show 0 ≤ w-1 by omega)
    have := Int.mul_pos hz hz
    have mz := Int.mul_pos (show 0 < m by omega) hz
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) (Int.le_of_lt mz)
    unfold N at g
    unfold code
    grind
  have cap := Int.mul_le_mul_of_nonneg_left win.2 (Int.le_of_lt hk)
  rw [show k*(A*A)=m*m by rw [← ab,bk]; grind] at cap
  have := Int.mul_pos hk win.1
  let s := code m u v+k*code m z w
  have es : A*s=delta m*p := by
    unfold s
    rw [Int.mul_add,← Int.mul_assoc,bk.symm]
    exact eq
  have dvd : delta m ∣ 4*s := by
    refine ⟨9*B*p-s,?_⟩
    have := congrArg (fun t => 9*B*t) es
    have := congrArg (fun t => 9*t*s) ab
    unfold delta at *
    grind
  have := Int.le_of_dvd (show 0 < 4*s by unfold s; omega) dvd
  unfold s at *
  omega

theorem no_chain_link {m A B z w u v : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (ab : A*B=m*m) (chain : A ∣ B)
    (hz : 0 < z) (hw : 0 < w) (g : N m z w=A*A)
    (hu : 0 < u) (hv : 0 < v) (h : N m u v=B*B) : ¬ Link m A B u v z w := by
  intro al
  obtain ⟨⟨_,e⟩,⟨_,f⟩⟩ := lines al
  rcases Int.le_total u v with le|le
  · exact chain_impossible hm ha ab chain hz hw g hu hv le h e
  · exact chain_impossible hm ha ab chain hw hz ((flip _ _ _).trans g)
      hv hu le ((flip _ _ _).trans h) f

theorem norms_without_link :
    (37:Int)*148=74*74 ∧ N 74 1 6=37*37 ∧ N 74 4 24=148*148 ∧
      ¬ Link 74 37 148 4 24 1 6 := by
  refine ⟨by decide,by unfold N; decide,by unfold N; decide,?_⟩
  exact no_chain_link (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by unfold N; decide) (by decide) (by decide) (by unfold N; decide)


private def viable (t : Nat) : Bool :=
  let w := mate 41693 29929 t
  decide (N 41693 t w=29929*29929 → t=0 ∨ t=31)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : (List.range 85).all viable = true := by decide +kernel

private theorem badPair {z w : Int}
    (bad : let (u,v) := reversePair 41693 58081 z w
           N 41693 u v ≠ 58081*58081) : ¬ Test 41693 29929 58081 z w := by
  intro test
  obtain ⟨u,v,e⟩ : ∃ u v, reversePair 41693 58081 z w=(u,v) := ⟨_,_,rfl⟩
  unfold Test at test
  rw [e] at bad test
  exact bad test.2.2.2.2.2.1

theorem reject41693 :
    (29929:Int)*58081=41693*41693 ∧ Nat.gcd 29929 58081=1 ∧
    N 41693 31 231=29929*29929 ∧ ¬ ∃ t, Seed 41693 29929 58081 t := by
  refine ⟨by decide,by decide,by unfold N; decide,?_⟩
  rintro ⟨t,ht,_,cap,e⟩
  have lim : t < 85 := by
    apply Int.lt_of_not_ge
    intro ge
    have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 85) ge
    omega
  have norm : N 41693 t (mate 41693 29929 t)=29929*29929 := by
    rcases e with l|r
    · exact l.2.2.1
    · exact (flip _ _ _).trans r.2.2.1
  have row := List.all_eq_true.mp table t.toNat (List.mem_range.mpr (by omega))
  unfold viable at row
  simp only [decide_eq_true_eq,Int.toNat_of_nonneg (Int.le_of_lt ht)] at row
  have : t=31 := by have := row norm; omega
  subst t
  rw [show mate 41693 29929 31=231 by decide +kernel] at e
  rcases e with l|r
  · exact badPair (by decide +kernel) l
  · exact badPair (by decide +kernel) r

end Markov
