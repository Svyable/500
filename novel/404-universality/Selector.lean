import Solution

namespace Fixed
set_option maxHeartbeats 3000000

def Down {I : Type} (K : (I → Prop) → Prop) :=
  ∀ S T, (∀ i, S i → T i) → K T → K S

def Spectrum {I : Type} (T : I → Int → Prop) (P : Int) (S : I → Prop) :=
  ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C

-- Target: choose every tile before seeing even the compatibility rule.
def Selector (N v : Nat) :=
  ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧ (∀ i, Cardinality N (T i)) ∧
    (∀ i j, T i = T j → i = j) ∧ (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
    ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S)

variable {I : Type} {c M D : Int} {a b : I → Int} {fs : List (I → Prop)}

theorem changeCode (h : Code c D a fs) (e : ∀ i, D ∣ b i - a i) :
    Code c D b fs := by
  refine ⟨h.1,h.2.1,?_⟩
  intro S ne
  obtain ⟨yes,no⟩ := h.2.2 S ne
  constructor
  · intro f
    obtain ⟨r,hr,rd,g⟩ := yes f
    refine ⟨r,hr,rd,fun i hi => ?_⟩
    simpa using Int.dvd_add (Int.dvd_trans rd (e i)) (g i hi)
  intro f w X per sel
  apply no f w X per
  intro i hi
  have step := per.ofdvd (show X*D ∣ X*(b i-a i) from by obtain ⟨k,hk⟩ := e i; exact ⟨k,by rw [hk,Int.mul_assoc]⟩)
  have p := (sel i hi).add (step.mul (-1))
  rwa [Int.mul_sub,Int.mul_neg_one,show X*b i + -(X*b i-X*a i) = X*a i by omega] at p

-- One new coprime modulus per requested family. The old residues survive.
theorem simultaneous (c : Int) (hc : 1 < c) (F : List (List (I → Prop))) :
    ∃ (M : Int) (a : I → Int), 1 < M ∧ (∃ k, M = 1+c*k) ∧
      ∀ fs ∈ F, ∃ D, D ∣ M ∧ Code c D a fs := by
  induction F with
  | nil => exact ⟨1+c,fun _ => 0,by omega,⟨1,by simp⟩,by simp⟩
  | cons fs F ih =>
    obtain ⟨M,a,hm,⟨t,ht⟩,old⟩ := ih
    have cm : 1 < c*M := by
      have := Int.mul_lt_mul_of_pos_left hm (by omega : 0<c)
      rw [Int.mul_one] at this
      omega
    obtain ⟨R,b,hr,⟨k,hk⟩,new⟩ := encode _ cm fs
    let d := fun i => a i + c*M*k*(a i-b i)
    have big := Int.mul_lt_mul_of_pos_left hr (by omega : 0<M)
    rw [Int.mul_one] at big
    refine ⟨M*R,d,by omega,⟨t+M*M*k,?_⟩,?_⟩
    · rw [hk,Int.mul_add,Int.mul_one,Int.mul_add c t,← Int.add_assoc,← ht]
      alg
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · refine ⟨R,Int.dvd_mul_left _ _,changeCode ⟨hr,⟨M*k,by rw [hk,Int.mul_assoc]⟩,new⟩ ?_⟩
      intro i
      exact ⟨a i-b i,by unfold d; rw [hk]; alg⟩
    obtain ⟨D,div,hD⟩ := old g mem
    refine ⟨D,dm div R,changeCode hD ?_⟩
    intro i
    unfold d
    rw [show ∀ x : Int, a i + x - a i = x by intro x; omega]
    exact dm (dm (md c div) k) _

variable {A B L U V X Y P Q : Int}

-- The original coordinate shifts still work in every quotient.
theorem project (H : Ax A B M L U V X Y Q)
    {u v x y : Int} (J : Ax A B D L u v x y P) (d : D ∣ M) :
    P ∣ Q ∧ Ax A B D L U V X Y P := by
  have pq := J.joint H.pA H.pB (Int.dvd_trans d H.pM) H.pL
  exact ⟨pq,J.ha,J.hb,J.hm,J.hl,J.pp,H.one,Int.dvd_trans pq H.ua,
    Int.dvd_trans pq H.vb,J.joint (dm H.xA _) (dm H.xB _) (Int.dvd_mul_left _ _) (dm H.xL _),
    Int.dvd_trans pq H.yl,H.uB,Int.dvd_trans d H.uM,H.uL,H.vA,Int.dvd_trans d H.vM,
    H.vL,H.xA,H.xB,H.xL,H.yA,H.yB,Int.dvd_trans d H.yM,J.pA,J.pB,J.pM,J.pL,J.oddM,J.oddL⟩

theorem enumerate (l : List I) :
    ∃ ps : List (I → Prop), ∀ p : I → Prop, (∀ i, p i → i ∈ l) → p ∈ ps := by
  classical
  induction l with
  | nil =>
    refine ⟨[fun _ => False],fun p h => List.mem_singleton.mpr ?_⟩
    funext i
    exact propext ⟨fun hi => by simpa using h i hi,False.elim⟩
  | cons x l ih =>
    obtain ⟨ps,h⟩ := ih
    refine ⟨ps ++ ps.map (fun p i => i=x ∨ p i),fun p hp => ?_⟩
    by_cases hx : p x
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨fun i => p i ∧ i ≠ x,h _ ?_,?_⟩
      · intro i hi
        exact (List.mem_cons.mp (hp i hi.1)).resolve_left hi.2
      funext i
      apply propext
      constructor
      · rintro (rfl | g)
        · exact hx
        exact g.1
      intro g
      by_cases e : i=x
      · exact .inl e
      exact .inr ⟨g,e⟩
    apply List.mem_append_left
    exact h p fun i hi => (List.mem_cons.mp (hp i hi)).resolve_left (fun e => hx (e ▸ hi))

theorem allRules (v : Nat) :
    ∃ F : List (List (Fin v → Prop)), ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ fs ∈ F, ∀ S, K S ↔ Face fs S := by
  classical
  obtain ⟨ps,h⟩ := enumerate (List.finRange v)
  have full (p : Fin v → Prop) := h p (by simp)
  obtain ⟨ks,g⟩ := enumerate ps
  refine ⟨ks.map (fun K => ps.filter (fun p => decide (K p))),fun K down => ?_⟩
  refine ⟨_,List.mem_map_of_mem (f:=fun K => ps.filter (fun p => decide (K p)))
    (g K (fun i _ => full i)),?_⟩
  intro S
  constructor
  · intro hs
    exact ⟨S,List.mem_filter.mpr ⟨full S,decide_eq_true hs⟩,fun _ hi => hi⟩
  rintro ⟨T,mem,sub⟩
  exact down S T sub (of_decide_eq_true (List.mem_filter.mp mem).2)

-- The singleton tests even distinguish tiles by their sets of complements.
theorem period_selector {N : Nat} (h : 1<N) (bad : ¬PrimePower N) (v : Nat) :
    Selector N v := by
  obtain ⟨n,m,hn,hm,rfl,cp⟩ := factor h bad
  obtain ⟨s,t,e⟩ := cp
  let L := 1+2*(n:Int)*m
  have big := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) (by omega : (0:Int)<n)) (by omega : (0:Int)<m)
  have hl : 1<L := by unfold L;omega
  have c : 1<2*(n:Int)*m*L := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*(n:Int)*m by omega) (by omega : 0 ≤ L)
    rw [Int.mul_one,Int.mul_comm L] at this
    omega
  obtain ⟨F,cover⟩ := allRules v
  obtain ⟨M,a,hM,hz,codes⟩ := simultaneous _ c F
  obtain ⟨U,V,X,Y,Q,H⟩ := buildAx (by omega : 1<(n:Int)) (by omega : 1<(m:Int)) hM hl e rfl hz
  let T := fun i : Fin v => tile n m U V X Y Q (a i) 0
  have rule (K : (Fin v → Prop) → Prop) (down : Down K) :
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S) := by
    obtain ⟨fs,mem,eq⟩ := cover K down
    obtain ⟨D,d,hd,z,code⟩ := codes fs mem
    obtain ⟨u,w,x,y,P,J⟩ := buildAx H.ha H.hb hd hl e rfl z
    obtain ⟨pq,G⟩ := project H J d
    refine ⟨P,J.pp,pq,?_⟩
    intro S ne
    rw [eq S]
    have same (i : Fin v) : T i = tile n m U V X Y P (a i) 0 := by
      funext w
      simp only [T,tile,pt,Int.mul_zero]
    constructor
    · intro f
      obtain ⟨r,hr,rm,g⟩ := (code S ne).1 f
      refine ⟨W n m D L r,leastW G hr rm,fun i hi => ?_⟩
      rw [same]
      exact positive G hr rm (g i hi) _
    rintro ⟨C,least,tiles⟩
    apply Classical.byContradiction
    intro nf
    apply negative G (z:=fun _ => 0) ne ((code S ne).2 nf) least
    intro i hi
    rw [← same]
    exact tiles i hi
  refine ⟨Q,T,H.pp,fun i => flatten hm (size H _ _),?_,fun i => lattice H ⟨s,t,e⟩ _ _,rule⟩
  intro i j eq
  obtain ⟨P,_,_,test⟩ := rule (fun S => ∀ k, S k → i=k)
    (fun _ _ sub yes k hk => yes k (sub k hk))
  obtain ⟨C,least,tiles⟩ := (test (fun k => i=k) ⟨i,rfl⟩).mp (fun _ h => h)
  apply (test (fun k => j=k) ⟨j,rfl⟩).mpr _ j rfl
  refine ⟨C,least,?_⟩
  rintro k rfl
  rw [← eq]
  exact tiles i rfl

#print axioms period_selector

theorem six_selector (v : Nat) : Selector 6 v := by
  apply period_selector (by decide)
  rintro ⟨p,k,hp,_,e⟩
  have div (r : Nat) (hr : r ∣ 6) (big : 1 < r) : p ∣ r := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,t,eq⟩ := powerBez (bez p r hp no) k
    rw [← e] at eq
    have d : (r:Int) ∣ (1:Int) := by
      rw [← eq]
      exact Int.dvd_add (dm (by exact_mod_cast hr) _) (Int.dvd_mul_right _ _)
    have : r ∣ 1 := Int.ofNat_dvd.mp d
    exact Nat.not_le_of_gt big (Nat.le_of_dvd (by decide) this)
  have two := div 2 (by decide) (by decide)
  have three := div 3 (by decide) (by decide)
  have one : p ∣ 1 := Nat.dvd_sub three two
  exact Nat.not_le_of_gt hp.1 (Nat.le_of_dvd (by decide) one)

#print axioms six_selector
end Fixed
