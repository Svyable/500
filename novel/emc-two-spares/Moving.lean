import Overlap

/-! Exchange constraints on moving links and the rank-two matching theorem. -/
open Finset Rainbow FarEMC
namespace MovingEMC

variable {α : Type*} [DecidableEq α] {S X Y : Finset α}
  {F M : Finset (Finset α)} {r s : ℕ}

def Packing (F M : Finset (Finset α)) : Prop :=
  M ⊆ F ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def link (S : Finset α) (F : Finset (Finset α)) (X : Finset α) :=
  S.filter fun x => x ∉ X ∧ insert x X ∈ F

private theorem extend {e : Finset α} (p : Packing F M) (h : e ∈ F) (ne : e.Nonempty)
    (off : ∀ f ∈ M, Disjoint e f) :
    Packing F (insert e M) ∧ (insert e M).card = M.card+1 := by
  have out : e ∉ M := fun a => ne.ne_empty (disjoint_self.mp (off e a))
  refine ⟨⟨insert_subset h p.1,?_⟩,card_insert_of_notMem out⟩
  intro f hf g hg n
  rcases mem_insert.mp hf with rfl|a <;> rcases mem_insert.mp hg with rfl|b
  · exact False.elim (n rfl)
  · exact off _ b
  · exact (off _ a).symm
  exact p.2 _ a _ b n

/-- Two disjoint cores outside a full matching cannot use distinct
completion points in one matching edge. -/
theorem exchange (lim : MatchingBound F s) (p : Packing F M) (size : M.card = s)
    (a : ∀ f ∈ M, Disjoint X f) (b : ∀ f ∈ M, Disjoint Y f) (d : Disjoint X Y)
    {e} (he : e ∈ M) {x y} (hx : x ∈ e) (hy : y ∈ e)
    (u : insert x X ∈ F) (v : insert y Y ∈ F) : x = y := by
  by_contra ne
  have off {z} (hz : z ∈ e) {T : Finset α} (h : ∀ f ∈ M, Disjoint T f) :
      ∀ f ∈ M.erase e, Disjoint (insert z T) f := by
    intro f hf
    obtain ⟨n,m⟩ := mem_erase.mp hf
    exact disjoint_insert_left.mpr ⟨disjoint_left.mp (p.2 e he f m n.symm) hz,h f m⟩
  have t : Packing F (M.erase e) := ⟨(erase_subset _ _).trans p.1,
    fun f hf g hg => p.2 f (mem_of_mem_erase hf) g (mem_of_mem_erase hg)⟩
  obtain ⟨w,c⟩ := extend t u (insert_nonempty _ _) (off hx a)
  have sep : Disjoint (insert y Y) (insert x X) :=
    disjoint_insert_left.mpr ⟨fun l => disjoint_right.mp (a e he) hy
      ((mem_insert.mp l).resolve_left (Ne.symm ne)),
      disjoint_insert_right.mpr ⟨disjoint_right.mp (b e he) hx,d.symm⟩⟩
  obtain ⟨z,k⟩ := extend w v (insert_nonempty _ _) (by
    intro f hf
    rcases mem_insert.mp hf with rfl|h
    · exact sep
    exact off hy b f h)
  have := lim _ z.1 z.2
  rw [card_erase_of_mem he] at c
  omega

private theorem cover (lim : MatchingBound F s) (p : Packing F M) (size : M.card = s)
    (a : ∀ f ∈ M, Disjoint X f) :
    (link S F X).card ≤ ∑ e ∈ M, (link S F X ∩ e).card := by
  have sub : link S F X ⊆ M.biUnion (fun e => link S F X ∩ e) := by
    intro x hx
    by_contra bad
    have off (f) (hf : f ∈ M) : Disjoint (insert x X) f :=
      disjoint_insert_left.mpr ⟨fun m => bad (mem_biUnion.mpr
        ⟨f,hf,mem_inter.mpr ⟨hx,m⟩⟩),a f hf⟩
    obtain ⟨w,c⟩ := extend p (mem_filter.mp hx).2.2 (insert_nonempty _ _) off
    have := lim _ w.1 w.2
    omega
  exact (card_le_card sub).trans card_biUnion_le

/-- The same matching controls both links, block by block, in every rank. -/
theorem link_sum (hr : 2 ≤ r) (u : F ⊆ S.powersetCard r)
    (lim : MatchingBound F s) (p : Packing F M) (size : M.card = s)
    (a : ∀ f ∈ M, Disjoint X f) (b : ∀ f ∈ M, Disjoint Y f) (d : Disjoint X Y) :
    (link S F X).card + (link S F Y).card ≤ s*r := by
  apply (Nat.add_le_add (cover (S := S) lim p size a) (cover (S := S) lim p size b)).trans
  rw [← sum_add_distrib]
  have bound (e) (he : e ∈ M) :
      (link S F X ∩ e).card + (link S F Y ∩ e).card ≤ r := by
    have ce := (mem_powersetCard.mp (u (p.1 he))).2
    have unique (x) (hx : x ∈ link S F X ∩ e) (y) (hy : y ∈ link S F Y ∩ e) : x = y :=
      exchange lim p size a b d he (mem_inter.mp hx).2 (mem_inter.mp hy).2
        (mem_filter.mp (mem_inter.mp hx).1).2.2 (mem_filter.mp (mem_inter.mp hy).1).2.2
    rcases (link S F X ∩ e).eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,card_empty,zero_add,← ce]; exact card_le_card inter_subset_right
    rcases (link S F Y ∩ e).eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h,card_empty,add_zero,← ce]; exact card_le_card inter_subset_right
    have l : (link S F X ∩ e).card ≤ 1 := card_le_one.mpr fun z hz w hw =>
      (unique z hz y hy).trans (unique w hw y hy).symm
    have m : (link S F Y ∩ e).card ≤ 1 := card_le_one.mpr fun z hz w hw =>
      (unique x hx z hz).symm.trans (unique x hx w hw)
    omega
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,size] using sum_le_sum bound

/-- Every missing edge has a full matching avoiding it. -/
def Saturated (S : Finset α) (F : Finset (Finset α)) (r s : ℕ) : Prop :=
  ∀ e ∈ S.powersetCard r, e ∉ F →
    ∃ M, Packing F M ∧ M.card = s ∧ ∀ f ∈ M, Disjoint e f

theorem saturate (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s) :
    ∃ G, F ⊆ G ∧ G ⊆ S.powersetCard r ∧ MatchingBound G s ∧ Saturated S G r s := by
  let L := S.powersetCard r
  classical
  let R := L.powerset.filter fun G => F ⊆ G ∧ MatchingBound G s
  have h : F ∈ R := mem_filter.mpr ⟨mem_powerset.mpr u,Subset.refl F,lim⟩
  obtain ⟨G,hg,mx⟩ := exists_max_image R Finset.card ⟨F,h⟩
  obtain ⟨l,a,b⟩ := mem_filter.mp hg
  have v := mem_powerset.mp l
  refine ⟨G,a,v,b,?_⟩
  intro e he ne
  have bad : ¬ MatchingBound (insert e G) s := by
    intro p
    have z := mx (insert e G) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he v),
      a.trans (subset_insert _ _),p⟩)
    rw [card_insert_of_notMem ne] at z
    omega
  unfold MatchingBound at bad
  push Not at bad
  obtain ⟨B,t,p,large⟩ := bad
  have sub : B.erase e ⊆ G := fun x hx =>
    (mem_insert.mp (t (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  have m : Packing G (B.erase e) := ⟨sub,fun x hx y hy =>
    p x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
  have small := b _ sub m.2
  have eb : e ∈ B := by
    by_contra n
    rw [erase_eq_of_notMem n] at small
    omega
  refine ⟨B.erase e,m,by rw [card_erase_of_mem eb] at *; omega,?_⟩
  exact fun f hf => p e eb f (mem_of_mem_erase hf) (mem_erase.mp hf).1.symm

private theorem double (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    simpa only [Nat.choose_one_right,Nat.succ_eq_add_one,Nat.add_sub_cancel,
      Nat.mul_comm 2] using (Nat.add_one_mul_choose_eq n 1).symm

/-- The mixed clique and degree estimate lies below the chord joining
its endpoints, with a quadratic remainder. -/
theorem chord (n s t : ℕ) (hn : 2*s+1 ≤ n) (ht : t ≤ s) :
    2*((2*s+1-t).choose 2 + (n-(2*s+1-t))*t) + 3*t*(s-t) ≤
      2*max ((2*s+1).choose 2) (n.choose 2 - (n-s).choose 2) := by
  have p := Nat.choose_le_choose 2 (show n-s ≤ n by omega)
  have l : 2*((2*s+1-t).choose 2 + (n-(2*s+1-t))*t) + 3*t*(s-t) + (5*s+3)*t =
      2*(2*s+1).choose 2 + 2*n*t := by
    rw [Nat.mul_add,double,double]
    obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h,show 2*(t+a)+1-t = t+2*a+1 by omega,
      show 2*(t+a)+1+b-(t+2*a+1) = t+b by omega,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.add_sub_cancel]
    ring
  have z : 2*(n.choose 2 - (n-s).choose 2) + (5*s+3)*s =
      2*(2*s+1).choose 2 + 2*n*s := by
    apply Nat.add_right_cancel (m := 2*(n-s).choose 2)
    rw [Nat.add_right_comm,← Nat.mul_add,Nat.sub_add_cancel p,double,double,double]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ n by omega)
    rw [ha,show s+1+a-s = a+1 by omega,show s+1+a-1 = s+a by omega,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    ring
  by_cases q : 2*n ≤ 5*s+3
  · have := Nat.mul_le_mul_right t q
    have := le_max_left ((2*s+1).choose 2) (n.choose 2 - (n-s).choose 2)
    omega
  have := Nat.mul_le_mul_right (s-t) (show 5*s+3 ≤ 2*n by omega)
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at this
  have := Nat.mul_le_mul_left (5*s+3) ht
  have := Nat.mul_le_mul_left (2*n) ht
  have := le_max_right ((2*s+1).choose 2) (n.choose 2 - (n-s).choose 2)
  omega

private abbrev N (S : Finset α) (F : Finset (Finset α)) (x : α) := link S F {x}

private theorem ore (u : F ⊆ S.powersetCard 2) (lim : MatchingBound F s)
    (sat : Saturated S F 2 s) {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (miss : {x,y} ∉ F) : (N S F x).card + (N S F y).card ≤ s*2 := by
  obtain ⟨M,p,a,h⟩ := sat {x,y} (mem_powersetCard.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair ne⟩) miss
  exact link_sum (by decide) u lim p a
    (fun f hf => (h f hf).mono_left (singleton_subset_iff.mpr (mem_insert_self _ _)))
    (fun f hf => (h f hf).mono_left (subset_insert _ _)) (by simp [ne])

/-- A common set B of vertices supports the clique term. Every vertex
outside B pays the complementary degree bound t. -/
theorem split (hn : (s+1)*2 ≤ S.card) (u : F ⊆ S.powersetCard 2)
    (lim : MatchingBound F s) (sat : Saturated S F 2 s) :
    ∃ t ≤ s, ∃ B ⊆ S, B.card = 2*s+1-t ∧
      (∀ y ∈ S \ B, (link S F {y}).card ≤ t) ∧
      (t = s → ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ({x,y} : Finset α) ∉ F →
        (link S F {x}).card ≤ s) := by
  classical
  let U := S.filter fun x => ∃ y ∈ S, x ≠ y ∧ ({x,y} : Finset α) ∉ F
  have non : U.Nonempty := by
    obtain ⟨A,p,a,h,_⟩ := PartitionEMC.extend (r := 2) (by decide) (A := ∅)
      (by simp [PartitionEMC.Block]) S (by simp) (s+1) hn
    by_contra none
    have sub : A ⊆ F := by
      intro e he
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (p.1 e he)
      by_contra bad
      exact none ⟨x,mem_filter.mpr ⟨h _ he (mem_insert_self _ _),
        y,h _ he (by simp),ne,bad⟩⟩
    have := lim A sub p.2
    omega
  obtain ⟨x,hx,mx⟩ := exists_max_image U (fun y => (N S F y).card) non
  obtain ⟨xs,y,ys,ne,miss⟩ := mem_filter.mp hx
  have z := ore u lim sat xs ys ne miss
  let D := max s (N S F x).card
  have dx : D ≤ 2*s := by unfold D; omega
  have ds : s ≤ D := le_max_left _ _
  have sub : insert x (N S F x) ⊆ S := insert_subset xs (filter_subset _ _)
  have off : x ∉ N S F x := fun a => (mem_filter.mp a).2.1 (mem_singleton_self _)
  obtain ⟨B,b,c,d⟩ := exists_subsuperset_card_eq (n := D+1) sub
    (by rw [card_insert_of_notMem off]; unfold D; omega) (by omega)
  refine ⟨2*s-D,by omega,B,c,by omega,?_,?_⟩
  case refine_2 =>
    intro eq w ws z zs n bad
    have v := mx w (mem_filter.mpr ⟨ws,z,zs,n,bad⟩)
    change (N S F w).card ≤ s
    unfold D at eq
    omega
  intro w hw
  obtain ⟨ws,wb⟩ := mem_sdiff.mp hw
  have wx : w ≠ x := by rintro rfl; exact wb (b (mem_insert_self _ _))
  have bad : ({w,x} : Finset α) ∉ F := fun l =>
    wb (b (mem_insert_of_mem (mem_filter.mpr ⟨ws,by simpa using wx,l⟩)))
  have v := mx w (mem_filter.mpr ⟨ws,x,xs,wx,bad⟩)
  have l := ore u lim sat ws xs wx bad
  change (N S F w).card ≤ _
  unfold D
  omega

private theorem countCore (u : F ⊆ S.powersetCard 2) {B : Finset α} (c : B ⊆ S)
    {t : ℕ} (low : ∀ y ∈ S \ B, (link S F {y}).card ≤ t) :
    F.card ≤ (B.powersetCard 2 ∩ F).card + (S.card-B.card)*t := by
  let row := fun y => (N S F y).image (fun x => ({x,y} : Finset α))
  have sub : F ⊆ (B.powersetCard 2 ∩ F) ∪ (S \ B).biUnion row := by
    intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp (u he)
    by_cases h : e ⊆ B
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨h,b⟩,he⟩)
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp b
    have xs := a (mem_insert_self _ _)
    have ys := a (show y ∈ ({x,y} : Finset α) by simp)
    apply mem_union_right
    by_cases l : y ∈ B
    · have m : x ∉ B := fun p => h (insert_subset p (singleton_subset_iff.mpr l))
      rw [pair_comm] at he ⊢
      exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨xs,m⟩,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨ys,by simpa using ne.symm,he⟩,rfl⟩⟩
    exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨ys,l⟩,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨xs,by simpa using ne,he⟩,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have v (y) (hy : y ∈ S \ B) : (row y).card ≤ t := card_image_le.trans (low y hy)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset c] using sum_le_sum v

/-- Erdős–Gallai with a deficit determined by a saturated extension. -/
theorem graph_gap (hn : (s+1)*2 ≤ S.card) (u : F ⊆ S.powersetCard 2)
    (lim : MatchingBound F s) :
    ∃ t ≤ s, ∃ B ⊆ S, B.card = 2*s+1-t ∧
      (∀ y ∈ S \ B, (link S F {y}).card ≤ t) ∧
      2*F.card + 3*t*(s-t) ≤
        2*max ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2) := by
  obtain ⟨G,h,v,l,m⟩ := saturate u lim
  obtain ⟨t,ht,B,c,a,b,_⟩ := split hn v l m
  have low (y) (hy : y ∈ S \ B) : (link S F {y}).card ≤ t := by
    apply le_trans _ (b y hy)
    apply card_le_card
    intro x hx
    obtain ⟨p,q,r⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨p,q,h r⟩
  have z := (countCore u c low).trans (Nat.add_le_add_right
    (card_le_card (inter_subset_left (s₁ := B.powersetCard 2) (s₂ := F))) _)
  rw [card_powersetCard] at z
  rw [a] at z
  exact ⟨t,ht,B,c,a,low,(Nat.add_le_add_right (Nat.mul_le_mul_left 2 z) _).trans
    (chord _ _ _ (by omega) ht)⟩

theorem graph (hn : (s+1)*2 ≤ S.card) (u : F ⊆ S.powersetCard 2)
    (lim : MatchingBound F s) :
    F.card ≤ max ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := graph_gap hn u lim
  omega

private theorem full (hn : (s+1)*2 ≤ S.card) (u : F ⊆ S.powersetCard 2)
    (eq : F.card = max ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2))
    {t} (ht : t ≤ s) {B : Finset α} (c : B ⊆ S) (a : B.card = 2*s+1-t)
    (b : ∀ y ∈ S \ B, (link S F {y}).card ≤ t) : B.powersetCard 2 ⊆ F := by
  have p := countCore u c b
  have z := chord S.card s t (by omega) ht
  rw [a] at p
  have e : B.powersetCard 2 ∩ F = B.powersetCard 2 := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [card_powersetCard,a]
    omega
  exact e ▸ (inter_subset_right : B.powersetCard 2 ∩ F ⊆ F)

theorem classification (hn : (s+1)*2 ≤ S.card) (u : F ⊆ S.powersetCard 2)
    (lim : MatchingBound F s)
    (eq : F.card = max ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2)) :
    (∃ B ⊆ S, B.card = 2*s+1 ∧ F = B.powersetCard 2) ∨
    (∃ C ⊆ S, C.card = s ∧ F = star S C 2) := by
  have sat : Saturated S F 2 s := by
    obtain ⟨G,h,v,l,m⟩ := saturate u lim
    have e := eq_of_subset_of_card_le h ((graph hn v l).trans eq.ge)
    exact e.symm ▸ m
  obtain ⟨t,ht,B,c,a,b,f⟩ := split hn u lim sat
  have p := countCore u c b
  have mono : (B.powersetCard 2 ∩ F).card ≤ B.card.choose 2 := by
    rw [← card_powersetCard]; exact card_le_card inter_subset_left
  have z := chord S.card s t (by omega) ht
  rw [a] at p mono
  have zero : 3*t*(s-t) = 0 := by omega
  by_cases t0 : t = 0
  · left
    have sub := full hn u eq ht c a b
    subst t
    refine ⟨B,c,a,(eq_of_subset_of_card_le sub ?_).symm⟩
    rw [card_powersetCard,a]
    simp only [Nat.mul_zero] at p
    omega
  have ts : t = s := by
    have := (Nat.mul_eq_zero.mp zero).resolve_left (by omega)
    omega
  classical
  let H := S.filter fun x => s < (link S F {x}).card
  have hs : H ⊆ S := filter_subset _ _
  have enough : s ≤ H.card := by
    by_contra bad
    have all : S.powersetCard 2 ⊆ F := by
      intro e he
      obtain ⟨es,ce⟩ := mem_powersetCard.mp he
      obtain ⟨D,hd,ds,cd⟩ := exists_subsuperset_card_eq (union_subset hs es)
        (n := s+1) (by have := card_union_le H e; omega) (by omega)
      have low (y) (hy : y ∈ S \ D) : (link S F {y}).card ≤ s := by
        by_contra h
        exact (mem_sdiff.mp hy).2 (hd (mem_union_left _ (mem_filter.mpr
          ⟨(mem_sdiff.mp hy).1,Nat.lt_of_not_ge h⟩)))
      exact full hn u eq (le_refl s) ds (by omega) low
        (mem_powersetCard.mpr ⟨subset_union_right.trans hd,ce⟩)
    obtain ⟨A,g,v,h,_⟩ := PartitionEMC.extend (r := 2) (by decide) (A := ∅)
      (by simp [PartitionEMC.Block]) S (by simp) (s+1) hn
    have := lim A (fun e he => all (mem_powersetCard.mpr ⟨h e he,g.1 e he⟩)) g.2
    omega
  obtain ⟨C,ch,cc⟩ := exists_subset_card_eq enough
  have cs := ch.trans hs
  have inside : star S C 2 ⊆ F := by
    intro e he
    obtain ⟨l,m⟩ := mem_sdiff.mp he
    obtain ⟨es,ce⟩ := mem_powersetCard.mp l
    obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp ce
    have xs := es (mem_insert_self _ _)
    have ys := es (show y ∈ ({x,y} : Finset α) by simp)
    by_contra bad
    have xl := f ts x xs y ys n bad
    have yl := f ts y ys x xs n.symm (by rwa [pair_comm])
    have xc : x ∉ C := fun h => (Nat.not_lt_of_ge xl) (mem_filter.mp (ch h)).2
    have yc : y ∉ C := fun h => (Nat.not_lt_of_ge yl) (mem_filter.mp (ch h)).2
    exact m (mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨xs,xc⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ys,yc⟩)),ce⟩)
  have small : F.card ≤ S.card.choose 2 - (S.card-s).choose 2 := by
    have h := countCore u c b
    have k := Nat.choose_le_choose 2 (show S.card-s ≤ S.card by omega)
    have d := double S.card
    have g := double (S.card-s)
    have l := double (s+1)
    have id : S.card*(S.card-1) = (S.card-s)*(S.card-s-1) + (s+1)*s +
        2*((S.card-(s+1))*s) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ S.card by omega)
      rw [hj,show s+1+j-1 = s+j by omega,show s+1+j-s = j+1 by omega,
        Nat.add_sub_cancel,Nat.add_sub_cancel_left]
      ring
    rw [show 2*s+1-t = s+1 by omega] at mono p
    rw [ts] at p
    rw [Nat.add_sub_cancel] at l
    omega
  right
  refine ⟨C,cs,cc,(eq_of_subset_of_card_le inside ?_).symm⟩
  rwa [size cs,cc]

theorem maximum (hn : (s+1)*2 ≤ S.card) :
    IsGreatest {q : ℕ | ∃ G : Finset (Finset α), G ⊆ S.powersetCard 2 ∧
      MatchingBound G s ∧ G.card = q}
      (max ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2)) := by
  constructor
  · rcases le_total ((2*s+1).choose 2) (S.card.choose 2 - (S.card-s).choose 2) with a|a
    · obtain ⟨C,c,h⟩ := exists_subset_card_eq (s := S) (n := s) (by omega)
      exact ⟨star S C 2,sdiff_subset,h ▸ admissible S C 2,by rw [size c,h,max_eq_right a]⟩
    obtain ⟨B,c,h⟩ := exists_subset_card_eq (s := S) (n := 2*s+1) (by omega)
    refine ⟨B.powersetCard 2,?_,?_,by rw [card_powersetCard,h,max_eq_left a]⟩
    · intro e he
      obtain ⟨l,m⟩ := mem_powersetCard.mp he
      exact mem_powersetCard.mpr ⟨l.trans c,m⟩
    intro A sub pair
    have d : (↑A : Set _).PairwiseDisjoint id := fun i hi j hj ne => pair i hi j hj ne
    have t : A.biUnion id ⊆ B := by
      intro x hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (sub he)).1 xe
    have l := card_le_card t
    rw [card_biUnion d,sum_congr rfl (show ∀ e ∈ A, (id e).card = 2 from
      fun _ a => (mem_powersetCard.mp (sub a)).2),sum_const,nsmul_eq_mul,Nat.cast_id,h] at l
    omega
  rintro _ ⟨G,u,l,rfl⟩
  exact graph hn u l

end MovingEMC

#print axioms MovingEMC.exchange
#print axioms MovingEMC.link_sum
#print axioms MovingEMC.saturate
#print axioms MovingEMC.chord
#print axioms MovingEMC.split
#print axioms MovingEMC.graph_gap
#print axioms MovingEMC.graph
#print axioms MovingEMC.classification
#print axioms MovingEMC.maximum
