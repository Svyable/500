import Solution

namespace Fixed
set_option maxHeartbeats 4000000

/- Target: ∀ N v, ∃ T D, ∀ fs, ∃ P ∣ D, ∀ nonempty S,
   Face fs S ↔ ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C. -/

variable {I : Type}

/-- One shift vector for all sublists, including the empty pattern. -/
theorem switches (c : Int) (hc : 1 < c) (pool : List (I → Prop)) :
    ∃ D a, 1 < D ∧ (∃ t : Int, D = 1+c*t) ∧
      ∀ fs : List (I → Prop), (∀ F ∈ fs, F ∈ pool) →
        ∃ M, M ∣ D ∧ Code c M a fs := by
  classical
  induction pool with
  | nil =>
    obtain ⟨D,a,h⟩ := encode c hc ([] : List (I → Prop))
    refine ⟨D,a,h.1,h.2.1,?_⟩
    rintro (_|⟨F,fs⟩) sub
    · exact ⟨D,Int.dvd_refl _,h⟩
    · exact False.elim (List.not_mem_nil (sub F List.mem_cons_self))
  | cons F pool ih =>
    obtain ⟨D,a,hd,td,old⟩ := ih
    let r := 1+c*D
    let b := fun i => a i + c*D*a i + if F i then 0 else -(c*D)
    have hr : 1 < r := by
      have := Int.mul_pos (by omega : 0<c) (by omega : 0<D)
      unfold r; omega
    have grow (w : Int) (hw : 1<w) (tw : ∃ t, w=1+c*t) :
        1<w*r ∧ ∃ t, w*r=1+c*t := by
      obtain ⟨t,ht⟩ := tw
      have := Int.mul_lt_mul_of_pos_left hr (by omega : 0<w)
      rw [Int.mul_one] at this
      exact ⟨by omega,t+w*D,by unfold r;alg⟩
    refine ⟨D*r,b,(grow D hd td).1,(grow D hd td).2,?_⟩
    intro fs sub
    let rest := fs.filter fun G => decide (G ≠ F)
    obtain ⟨M,md,hm,tm,code⟩ := old rest (by
      intro G h
      simp [rest] at h
      exact (List.mem_cons.mp (sub G h.1)).resolve_left h.2)
    have diff (i : I) : M ∣ b i-a i := by
      have d := Fixed.md c md
      unfold b
      split
      · rw [show a i+c*D*a i+0-a i=c*D*a i by omega]
        exact dm d _
      · rw [show a i+c*D*a i+ -(c*D)-a i=c*D*a i-c*D by omega]
        exact Int.dvd_sub (dm d _) d
    let K := if F ∈ fs then M*r else M
    have mk : M ∣ K := by unfold K;split <;> simp
    have smallK : K ∣ D*r ∧ 1<K ∧ ∃ t, K=1+c*t := by
      unfold K
      split
      · exact ⟨Int.mul_dvd_mul md (Int.dvd_refl _),grow M hm tm⟩
      · exact ⟨Int.dvd_trans md (Int.dvd_mul_right _ _),hm,tm⟩
    refine ⟨K,smallK.1,smallK.2.1,smallK.2.2,?_⟩
    intro S ne
    constructor
    · rintro ⟨G,hG,hsub⟩
      by_cases eq : G=F
      · subst G
        refine ⟨r,hr,by simp [K,hG],fun i hi => ⟨a i,?_⟩⟩
        simp [b,hsub i hi,r,Int.add_mul]
      obtain ⟨p,hp,pm,g⟩ := (code S ne).1 ⟨G,by simp [rest,hG,eq],hsub⟩
      refine ⟨p,hp,Int.dvd_trans pm mk,fun i hi => ?_⟩
      simpa using Int.dvd_add (Int.dvd_trans pm (diff i)) (g i hi)
    intro bad f X big h
    have left : inv f (X*M) := by
      by_cases e : F ∈ fs
      · have miss : ∃ i, S i ∧ ¬ F i := by
          apply Classical.byContradiction
          intro hn
          exact bad ⟨F,e,fun i hi => Classical.byContradiction fun z => hn ⟨i,hi,z⟩⟩
        obtain ⟨i,hi,ni⟩ := miss
        have g := (h i hi).mul M
        simp only [K,ite_eq_left e] at big
        simp only [b,ite_eq_right ni] at g
        have q := g.add (big.mul (1-a i))
        rwa [show X*(a i+c*D*a i+ -(c*D))*M+X*(M*r)*(1-a i)=X*M by unfold r;alg] at q
      · simpa [K,e] using big
    apply (code S ne).2 _ f X left
    · intro i hi
      have g := (h i hi).add ((left.ofdvd (Int.mul_dvd_mul (Int.dvd_refl X) (diff i))).mul (-1))
      rwa [show X*b i+X*(b i-a i)* -1=X*a i by alg] at g
    · rintro ⟨G,hG,hsub⟩
      exact bad ⟨G,(List.mem_filter.mp hG).1,hsub⟩

theorem allGroups (v : Nat) : ∃ pool : List (Fin v → Prop), ∀ F, F ∈ pool := by
  classical
  have aux (l : List (Fin v)) : ∃ pool : List (Fin v → Prop),
      ∀ F : Fin v → Prop, ∃ G ∈ pool, ∀ i ∈ l, F i ↔ G i := by
    induction l with
    | nil => exact ⟨[fun _ => False],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
    | cons x l ih =>
      obtain ⟨p,h⟩ := ih
      refine ⟨p.map (fun G i => i=x ∨ G i) ++ p.map (fun G i => i≠x ∧ G i),?_⟩
      intro F
      obtain ⟨G,hg,e⟩ := h F
      by_cases a : F x
      · refine ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨G,hg,rfl⟩)),?_⟩
        intro i hi
        by_cases b : i=x
        · simp [b,a]
        · simp [b,e i ((List.mem_cons.mp hi).resolve_left b)]
      · refine ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨G,hg,rfl⟩)),?_⟩
        intro i hi
        by_cases b : i=x
        · simp [b,a]
        · simp [b,e i ((List.mem_cons.mp hi).resolve_left b)]
  obtain ⟨p,h⟩ := aux (List.finRange v)
  refine ⟨p,fun F => ?_⟩
  obtain ⟨G,hg,e⟩ := h F
  rwa [show F=G from funext fun i => propext (e i (by simp))]

/-- Restrict the horizontal modulus while retaining the four coordinate lifts. -/
theorem restrictAx {A B D M L U V X Y P : Int} (H : Ax A B D L U V X Y P)
    (md : M ∣ D) (hm : 1<M) (hz : ∃ k, M=1+2*A*B*L*k)
    {s t : Int} (e : B*s+A*t=1) (l : L=1+2*A*B) :
    ∃ Q, Q ∣ P ∧ Ax A B M L U V X Y Q := by
  obtain ⟨_,_,_,_,Q,J⟩ := buildAx H.ha H.hb hm H.hl e l hz
  have qp := J.joint H.pA H.pB (Int.dvd_trans md H.pM) H.pL
  refine ⟨Q,qp,J.ha,J.hb,J.hm,J.hl,J.pp,H.one,Int.dvd_trans qp H.ua,
    Int.dvd_trans qp H.vb,?_,Int.dvd_trans qp H.yl,H.uB,Int.dvd_trans md H.uM,H.uL,
    H.vA,Int.dvd_trans md H.vM,H.vL,H.xA,H.xB,H.xL,H.yA,H.yB,Int.dvd_trans md H.yM,
    J.pA,J.pB,J.pM,J.pL,J.oddM,J.oddL⟩
  exact J.joint (dm H.xA _) (dm H.xB _) (Int.dvd_mul_left _ _) (dm H.xL _)

theorem allComplexes {N : Nat} (h : 1<N) (bad : ¬PrimePower N) (v : Nat) :
    ∃ (P : Int) (T : Fin v → Int → Prop), 0 < P ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j, T i=T j → i=j) ∧ (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ fs : List (Fin v → Prop), ∃ Q : Int, 0 < Q ∧ Q ∣ P ∧
        ∀ S : Fin v → Prop, (∃ i, S i) →
          (Face fs S ↔ ∃ C, Least C Q ∧ ∀ i, S i → Tiles (T i) C) := by
  obtain ⟨n,m,hn,hm,rfl,cp⟩ := factor h bad
  obtain ⟨s,t,e⟩ := cp
  let L := 1+2*(n:Int)*m
  have big := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) (by omega : (0:Int)<n)) (by omega : (0:Int)<m)
  have hl : 1<L := by unfold L;omega
  have c : 1<2*(n:Int)*m*L := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*(n:Int)*m by omega) (by omega : 0 ≤ L)
    rw [Int.mul_one,Int.mul_comm L] at this
    omega
  obtain ⟨pool,all⟩ := allGroups v
  obtain ⟨D,a,hM,hz,choose⟩ := switches _ c pool
  obtain ⟨U,V,X,Y,P,H⟩ := buildAx (by omega : 1<(n:Int)) (by omega : 1<(m:Int)) hM hl e rfl hz
  refine ⟨P,fun i => tile n m U V X Y P (a i) i.val,H.pp,fun i => flatten hm (size H _ _),?_,fun i => lattice H ⟨s,t,e⟩ _ _,?_⟩
  · intro i j g
    have h := separate H g
    exact Fin.ext (by omega)
  intro fs
  obtain ⟨M,md,hm',tz,code⟩ := choose fs (fun F _ => all F)
  obtain ⟨Q,qp,J⟩ := restrictAx H md hm' tz e rfl
  refine ⟨Q,J.pp,qp,?_⟩
  obtain ⟨k,hk⟩ := qp
  have same (i : Fin v) :
      tile n m U V X Y P (a i) i.val = tile n m U V X Y Q (a i) (k*i.val) := by
    funext w
    simp only [tile,pt,hk,Int.mul_assoc]
  intro S ne
  constructor
  · intro g
    obtain ⟨r,hr,rm,d⟩ := (code S ne).1 g
    refine ⟨W n m M L r,leastW J hr rm,fun i hi => ?_⟩
    dsimp only
    rw [same]
    exact positive J hr rm (d i hi) _
  rintro ⟨C,hC,T⟩
  apply Classical.byContradiction
  intro miss
  apply negative J (z:=fun i => k*i.val) ne ((code S ne).2 miss) hC
  intro i hi
  rw [← same]
  exact T i hi

#print axioms allComplexes

theorem translate {A B C : Int → Prop} {d : Int} (e : ∀ x, B x ↔ A (x-d))
    (h : Tiles A C) : Tiles B C := by
  intro t
  obtain ⟨a,⟨ha,ca⟩,uniq⟩ := h (t-d)
  refine ⟨a+d,⟨(e _).mpr (by simpa),by rwa [show t-(a+d)=t-d-a by omega]⟩,?_⟩
  rintro b ⟨hb,cb⟩
  have := uniq (b-d) ⟨(e _).mp hb,by rwa [show t-d-(b-d)=t-b by omega]⟩
  omega

/-- A single family of translation classes realizes every downward closed
predicate on nonempty subfamilies. The value on the empty set is immaterial. -/
theorem universalFamily {N : Nat} (h : 1<N) (bad : ¬PrimePower N) (v : Nat) :
    ∃ (P : Int) (T : Fin v → Int → Prop), 0 < P ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j, ∀ d : Int, (∀ x, T j x ↔ T i (x-d)) → i=j) ∧
      (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ K : (Fin v → Prop) → Prop,
        (∀ F S, K F → (∃ i, S i) → (∀ i, S i → F i) → K S) →
        ∃ Q : Int, 0 < Q ∧ Q ∣ P ∧
          ∀ S : Fin v → Prop, (∃ i, S i) →
            (K S ↔ ∃ C, Least C Q ∧ ∀ i, S i → Tiles (T i) C) := by
  classical
  obtain ⟨P,T,hp,sizeT,_,lat,realize⟩ := allComplexes h bad v
  refine ⟨P,T,hp,sizeT,?_,lat,?_⟩
  · intro i j d e
    obtain ⟨Q,_,_,test⟩ := realize [fun x => x=i]
    obtain ⟨C,l,g⟩ := (test (fun x => x=i) ⟨i,rfl⟩).mp
      ⟨_,List.mem_cons_self,fun _ a => a⟩
    have b := translate e (g i rfl)
    obtain ⟨F,hF,sub⟩ := (test (fun x => x=j) ⟨j,rfl⟩).mpr
      ⟨C,l,by rintro _ rfl; exact b⟩
    obtain rfl := List.mem_singleton.mp hF
    exact (sub j rfl).symm
  intro K down
  obtain ⟨p,all⟩ := allGroups v
  obtain ⟨Q,hq,d,test⟩ := realize (p.filter fun F => decide (K F))
  refine ⟨Q,hq,d,fun S ne => ?_⟩
  rw [← test S ne]
  constructor
  · exact fun hs => ⟨S,by simp [all S,hs],fun _ z => z⟩
  rintro ⟨F,hF,sub⟩
  exact down F S (of_decide_eq_true (List.mem_filter.mp hF).2) ne sub

#print axioms universalFamily
end Fixed
