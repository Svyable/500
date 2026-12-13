import Branching
namespace ProofAtlas500.Trifference.Network
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (Word n)} {F : Family n} {x y z : Word n}
  {S T : Block n} {i : Fin n}

def Invariant (C : Finset (Word n)) (F : Family n) :=
  ∀ a b c, Realizes F a b c → ∀ w ∈ choices C F a b c,
    pool C F a b w = pool C F a b c

noncomputable def packets (C : Finset (Word n)) (F : Family n) (x : Word n) (T : Block n) :=
  C.powerset.filter fun P => ∃ y z, Realizes F x y z ∧ rain x y z = T ∧ pool C F x y z = P

def arm (x : Word n) (i : Fin n) (P : Finset (Word n)) :=
  P.filter fun y => x i ≠ y i

private theorem flip_rain (x y z : Word n) : rain x y z = rain y x z := by
  ext; simp only [rain,mem_filter]; grind

private theorem rot_rain (x y z : Word n) : rain x y z = rain y z x := by
  ext; simp only [rain,mem_filter]; grind

private theorem flip_choice (C : Finset (Word n)) (F : Family n) (x y z : Word n) :
    choices C F x y z = choices C F y x z := by
  ext w
  simp only [choices,fiber,mem_filter,flip_rain x y w,flip_rain x y z,Realizes]
  grind

private theorem flip_pool (C : Finset (Word n)) (F : Family n) (x y z : Word n) :
    pool C F x y z = pool C F y x z := by
  simp only [pool,flip_choice C F x y z,flip_choice C F y z x,flip_choice C F z x y]
  rw [union_assoc,union_comm (choices C F z y x),← union_assoc]

private theorem arm_eq (hi : i ∈ rain x y z) :
    arm x i (pool C F x y z) = choices C F x y z ∪ choices C F z x y := by
  have hx : i ∈ rain y z x := by rwa [← rot_rain]
  have hy : i ∈ rain z x y := by rwa [← rot_rain]
  ext w
  constructor
  · intro hw
    obtain ⟨hw,ne⟩ := mem_filter.mp hw
    simp only [pool,mem_union] at hw
    rcases hw with (g|g)|g
    · exact mem_union_left _ g
    · have h : i ∈ rain y z w := by rw [(mem_filter.mp g).2.2]; exact hx
      obtain ⟨a,b,c⟩ := (mem_filter.mp hx).2
      obtain ⟨_,d,e⟩ := (mem_filter.mp h).2
      omega
    exact mem_union_right _ g
  intro hw
  refine mem_filter.mpr ⟨?_,?_⟩
  · simp only [pool,mem_union] at hw ⊢; tauto
  rcases mem_union.mp hw with g|g
  · have h : i ∈ rain x y w := by rw [(mem_filter.mp g).2.2]; exact hi
    exact (mem_filter.mp h).2.2.1
  have h : i ∈ rain z x w := by rw [(mem_filter.mp g).2.2]; exact hy
  exact (mem_filter.mp h).2.2.2

private theorem witness (fix : Invariant C F) (hi : i ∈ T) {P : Finset (Word n)}
    (hp : P ∈ packets C F x T) {w} (hw : w ∈ arm x i P) :
    ∃ v, Realizes F x w v ∧ rain x w v = T ∧ pool C F x w v = P := by
  obtain ⟨y,z,hr,rfl,rfl⟩ := (mem_filter.mp hp).2
  rw [arm_eq hi] at hw
  rcases mem_union.mp hw with g|g
  · obtain ⟨_,h,e⟩ := mem_filter.mp g
    obtain ⟨a,b,c,D,hd,hx,hy,hw⟩ := h
    refine ⟨y,⟨b,a,c.symm,D,hd,hx,hw,hy⟩,?_,?_⟩
    · rw [rot_rain x w y,flip_rain w y x,← rot_rain,e]
    rw [rotate_pool,flip_pool _ _ w y x,← rotate_pool,fix _ _ _ hr w g]
  obtain ⟨_,h,e⟩ := mem_filter.mp g
  refine ⟨z,rotate h,?_,?_⟩
  · rw [← rot_rain z x w,e,rot_rain z x y]
  rw [← rotate_pool (z := w),fix _ _ _ (rotate (rotate hr)) w g,rotate_pool]

theorem disjoint_arms (fix : Invariant C F) (sub : ∀ D ∈ F, D ⊆ C) (hi : i ∈ T) (x : Word n) :
    (↑(packets C F x T) : Set (Finset (Word n))).PairwiseDisjoint (arm x i) := by
  intro P hp Q hq ne
  refine disjoint_left.mpr fun w hw hw' => ?_
  obtain ⟨v,hv,ev,rfl⟩ := witness fix hi hp hw
  obtain ⟨u,hu,eu,rfl⟩ := witness fix hi hq hw'
  obtain ⟨D,hd,_,_,h⟩ := hu.2.2.2
  exact ne (fix _ _ _ hv u (mem_filter.mpr ⟨sub D hd h,hu,eu.trans ev.symm⟩)).symm

noncomputable def star (C : Finset (Word n)) (F : Family n) (x : Word n) (T : Block n) :=
  (partners C F x).filter fun y => T ∈ labels C F x y

theorem partition (fix : Invariant C F) (sub : ∀ D ∈ F, D ⊆ C) (hi : i ∈ T)
    (x : Word n) :
    (star C F x T).card = ∑ P ∈ packets C F x T, (arm x i P).card := by
  rw [← card_biUnion (disjoint_arms fix sub hi x)]
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨hw,hT⟩ := mem_filter.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hT
    have hr := (mem_filter.mp hz).2
    have hs (a b c : Word n) : choices C F a b c ⊆ C := filter_subset ..
    have hp : pool C F x w z ⊆ C := union_subset (union_subset (hs ..) (hs ..)) (hs ..)
    refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr hp,w,z,hr,rfl,rfl⟩,?_⟩
    rw [arm_eq hi]
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,rotate (rotate hr),rfl⟩)
  intro hw
  obtain ⟨P,hP,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,hr,e,_⟩ := witness fix hi hP h
  obtain ⟨D,hd,a,b,c⟩ := hr.2.2.2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub D hd b,hr.1,D,hd,a,b⟩,
    mem_image.mpr ⟨v,mem_filter.mpr ⟨sub D hd c,hr⟩,e⟩⟩

theorem rich_star (hc : Closed C S F) {D} (hd : D ∈ F) (hx : x ∈ D)
    (hs : S.card = n/100) :
    ∃ T ⊆ S, 2^(n/8+n/900-S.card) < (star C F x T).card := by
  let Y := partners C F x
  have allIn (y) (hy : y ∈ Y) : labels C F x y ⊆ S.powerset := by
    intro T hT
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hT
    obtain ⟨_,a,b,c,B,hb,u,v,w⟩ := mem_filter.mp hz
    exact mem_powerset.mpr ((hc.2.1 B hb).2.2 x u y v z w a b c).1
  have switch : ∑ T ∈ S.powerset, (star C F x T).card =
      ∑ y ∈ Y, (labels C F x y).card := by
    unfold star
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [← card_filter]
    congr 1
    ext T
    simp only [mem_filter]
    exact ⟨And.right,fun e => ⟨allIn y hy e,e⟩⟩
  have h : 2^(n/8+n/900) < ∑ y ∈ Y, (labels C F x y).card := by
    rw [pow_add]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hc.2.2.1 D hd x hx) (Nat.pow_pos (by decide)))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => (hc.2.2.2.1 x y (mem_filter.mp hy).2).le
  by_contra! no
  have he := sum_le_card_nsmul S.powerset _ _ (fun T ht => no T (mem_powerset.mp ht))
  rw [switch,smul_eq_mul,card_powerset,← pow_add,Nat.add_sub_of_le (by omega : S.card ≤ n/8+n/900)] at he
  exact h.not_ge he

theorem distinct_pools (ht : Trifferent C) (hc : Closed C S F) (hs : S.card = n/100)
    (fix : Invariant C F) {D} (hd : D ∈ F) (hx : x ∈ D) {K : ℕ}
    (cap : ∀ a b c, Realizes F a b c → (choices C F a b c).card ≤ K) :
    ∃ T ⊆ S, T.Nonempty ∧ 2^(n/8+n/900-S.card) < (packets C F x T).card * (2*K) := by
  obtain ⟨T,hT,h⟩ := rich_star hc hd hx hs
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans h)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp hy).2
  obtain ⟨_,a,b,c,B,hb,u,v,w⟩ := mem_filter.mp hz
  have sub := fun A ha => (hc.2.1 A ha).1
  obtain ⟨i,hi⟩ := ht _ (sub B hb u) _ (sub B hb v) _ (sub B hb w) a b c
  have hi' : i ∈ rain x y z := mem_filter.mpr ⟨mem_univ _,hi⟩
  refine ⟨_,hT,⟨i,hi'⟩,h.trans_le ?_⟩
  rw [partition fix sub hi',← smul_eq_mul]
  apply sum_le_card_nsmul
  intro P hp
  obtain ⟨r,s,hr,e,rfl⟩ := (mem_filter.mp hp).2
  rw [arm_eq (show i ∈ rain x r s by rwa [e]),two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (cap _ _ _ hr) (cap _ _ _ (rotate (rotate hr))))

#print axioms disjoint_arms
#print axioms partition
#print axioms rich_star
#print axioms distinct_pools
end ProofAtlas500.Trifference.Network
