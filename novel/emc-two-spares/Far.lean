import Rainbow

/-! A degree argument for arbitrary matching number, keeping the deficit. -/
open Finset Rainbow
namespace FarEMC
variable {α : Type*} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)} {r s : ℕ}

/-- The family of r-sets meeting C. -/
def star (S C : Finset α) (r : ℕ) := S.powersetCard r \ (S \ C).powersetCard r

theorem size {C : Finset α} (sub : C ⊆ S) (r : ℕ) :
    (star S C r).card = S.card.choose r - (S.card-C.card).choose r := by
  have u : (S \ C).powersetCard r ⊆ S.powersetCard r := by
    intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨a.trans sdiff_subset,b⟩
  rw [star,card_sdiff_of_subset u,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub]

theorem admissible (S C : Finset α) (r : ℕ) : MatchingBound (star S C r) C.card := by
  intro A sub pair
  have hit (e) (he : e ∈ A) : ∃ x ∈ C, x ∈ e := by
    obtain ⟨u,v⟩ := mem_sdiff.mp (sub he)
    obtain ⟨a,b⟩ := mem_powersetCard.mp u
    by_contra h
    exact v (mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨a hx,fun m => h ⟨x,m,hx⟩⟩,b⟩)
  choose p mem inc using hit
  by_cases z : Nonempty α
  · classical
    let f := fun e => if he : e ∈ A then p e he else Classical.choice z
    apply card_le_card_of_injOn f
    · intro e he
      change f e ∈ C
      unfold f
      rw [dite_eq_left (show e ∈ A from he)]
      exact mem e he
    intro e he g hg eq
    by_contra ne
    unfold f at eq
    rw [dite_eq_left (show e ∈ A from he),dite_eq_left (show g ∈ A from hg)] at eq
    exact disjoint_left.mp (pair e he g hg ne) (inc e he) (eq.symm ▸ inc g hg)
  have no : A = ∅ := eq_empty_of_forall_notMem (fun e he => z ⟨p e he⟩)
  simp [no]

private theorem link (hu : F ⊆ S.powersetCard r) {x : α} (hx : x ∈ S)
    (all : ∀ e ∈ F, x ∈ e) :
    F.card ≤ (S.card-1).choose (r-1) := by
  have u : F ⊆ ((S.erase x).powersetCard (r-1)).image (insert x) := by
    intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp (hu he)
    refine mem_image.mpr ⟨e.erase x,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase (all e he)⟩
    · intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,a (mem_erase.mp hz).2⟩
    rw [card_erase_of_mem (all e he),b]
  exact (card_le_card u).trans (card_image_le.trans (by
    rw [card_powersetCard,card_erase_of_mem hx]))

private theorem two (hu : F ⊆ S.powersetCard r) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (all : ∀ e ∈ F, x ∈ e ∧ y ∈ e) :
    F.card ≤ (S.card-2).choose (r-2) := by
  let H := F.image (fun e => e.erase x)
  have c : H.card = F.card := by
    apply card_image_of_injOn
    intro e he g hg eq
    change e.erase x = g.erase x at eq
    rw [← insert_erase (all e he).1,eq,insert_erase (all g hg).1]
  have a : H ⊆ (S.erase x).powersetCard (r-1) := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    obtain ⟨u,v⟩ := mem_powersetCard.mp (hu hg)
    exact mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp hz).1,u (mem_erase.mp hz).2⟩,by rw [card_erase_of_mem (all g hg).1,v]⟩
  have b := link a (mem_erase.mpr ⟨ne.symm,hy⟩) (by
    intro e he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact mem_erase.mpr ⟨ne.symm,(all g hg).2⟩)
  rw [c,card_erase_of_mem hx] at b
  exact b

private theorem charge {U : Finset α} {L : ℕ}
    (hit : ∀ e ∈ F, ∃ x ∈ U, x ∈ e)
    (bound : ∀ x ∈ U, (F.filter (fun e => x ∈ e)).card ≤ L) : F.card ≤ U.card * L := by
  have h : F ⊆ U.biUnion (fun x => F.filter (fun e => x ∈ e)) := by
    intro e he
    obtain ⟨x,a,b⟩ := hit e he
    exact mem_biUnion.mpr ⟨x,a,mem_filter.mpr ⟨he,b⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum bound).trans
    (by rw [sum_const,nsmul_eq_mul,Nat.cast_id])))

/-- A matching of size s avoiding x covers F and avoids x. -/
private theorem witness (hr : 2 ≤ r) (hu : F ⊆ S.powersetCard r)
    (hf : MatchingBound F s) {x : α}
    (full : ¬ MatchingBound (F.filter (fun e => x ∉ e)) (s-1)) :
    ∃ U ⊆ S, x ∉ U ∧ U.card ≤ s*r ∧ ∀ e ∈ F, ∃ y ∈ U, y ∈ e := by
  unfold MatchingBound at full
  push Not at full
  obtain ⟨A,sub,dis,sz⟩ := full
  have sf : A ⊆ F := sub.trans (filter_subset _ _)
  have c : A.card = s := by have := hf A sf dis; omega
  let U := A.biUnion id
  have count : U.card ≤ s*r := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (show ∀ e ∈ A, (id e).card = r from
      fun e he => (mem_powersetCard.mp (hu (sf he))).2),sum_const,nsmul_eq_mul,Nat.cast_id,c]
  refine ⟨U,?_,?_,count,?_⟩
  · intro z hz
    obtain ⟨e,he,m⟩ := mem_biUnion.mp hz
    exact (mem_powersetCard.mp (hu (sf he))).1 m
  · intro h
    obtain ⟨e,he,m⟩ := mem_biUnion.mp h
    exact (mem_filter.mp (sub he)).2 m
  intro e he
  by_contra h
  have sep (a) (ha : a ∈ A) : Disjoint e a :=
    disjoint_left.mpr (fun y b d => h ⟨y,mem_biUnion.mpr ⟨a,ha,d⟩,b⟩)
  have n : e ∉ A := by
    intro m
    have ce := (mem_powersetCard.mp (hu he)).2
    simp [disjoint_self.mp (sep e m)] at ce
    omega
  have v := hf (insert e A) (insert_subset he sf) (by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · contradiction
    · exact sep b v
    · exact (sep a u).symm
    exact dis _ u _ v ne)
  rw [card_insert_of_notMem n,c] at v
  omega

private theorem sparse (hr : 2 ≤ r) (hu : F ⊆ S.powersetCard r)
    (hf : MatchingBound F s) (pos : 0 < S.card)
    (all : ∀ x ∈ S, ¬ MatchingBound (F.filter (fun e => x ∉ e)) (s-1)) :
    F.card ≤ s * (s*r*r*(S.card-2).choose (r-2)) := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨U,su,_,cu,hit⟩ := witness hr hu hf (all z hz)
  have deg (x) (hx : x ∈ U) :
      (F.filter (fun e => x ∈ e)).card ≤ s*r*(S.card-2).choose (r-2) := by
    obtain ⟨V,sv,xv,cv,hv⟩ := witness hr hu hf (all x (su hx))
    refine (charge (U := V) (L := (S.card-2).choose (r-2))
      (fun e h => hv _ (mem_filter.mp h).1) ?_).trans (Nat.mul_le_mul_right _ cv)
    intro y hy
    apply two ((filter_subset _ _).trans ((filter_subset _ _).trans hu)) (su hx) (sv hy)
      (by rintro rfl; contradiction)
    exact fun e he => ⟨(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  exact (charge hit deg).trans ((Nat.mul_le_mul_right _ cu).trans (le_of_eq (by ring)))

private theorem step {n : ℕ} (hn : 0 < n) (hr : 0 < r) :
    n.choose r = (n-1).choose (r-1) + (n-1).choose r := by
  simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hn,Nat.sub_add_cancel hr] using
    Nat.choose_succ_succ (n-1) (r-1)

private theorem telescope (r s n : ℕ) (hr : 0 < r) (hn : s ≤ n) :
    s * (n-s).choose (r-1) + (n-s).choose r ≤ n.choose r := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have a := ih (n-1) (by omega)
    rw [show n-1-s = n-(s+1) by omega] at a
    have b := Nat.choose_le_choose (r-1) (show n-(s+1) ≤ n-1 by omega)
    rw [Nat.succ_mul,step (n := n) (by omega) hr]
    omega

/-- Either there is a genuine s-point cover or the family pays a deficit D.
All parameters in the numerical test refer to the original ground set. -/
theorem gap {D : ℕ} (hr : 2 ≤ r) (hs : s ≤ S.card)
    (hu : F ⊆ S.powersetCard r) (hf : MatchingBound F s)
    (test : s*r*r*(S.card-2).choose (r-2) + D ≤ (S.card-s).choose (r-1)) :
    (∃ C ⊆ S, C.card = s ∧ F ⊆ star S C r) ∨
      F.card + D + (S.card-s).choose r ≤ S.card.choose r := by
  induction s generalizing S F with
  | zero =>
    left
    refine ⟨∅,empty_subset _,rfl,?_⟩
    intro e he
    have a := hf {e} (singleton_subset_iff.mpr he) (by simp)
    simp at a
  | succ s ih =>
    by_cases full : ∀ x ∈ S, ¬ MatchingBound (F.filter (fun e => x ∉ e)) s
    · right
      have a := sparse hr hu hf (by omega) full
      have b := Nat.mul_le_mul_left (s+1) test
      rw [Nat.mul_add] at b
      have c := telescope r (s+1) S.card (by omega) hs
      have d := Nat.mul_le_mul_right D (show 1 ≤ s+1 by omega)
      omega
    push Not at full
    obtain ⟨x,hx,small⟩ := full
    let G := F.filter (fun e => x ∉ e)
    have ug : G ⊆ (S.erase x).powersetCard r := by
      intro e he
      obtain ⟨m,n⟩ := mem_filter.mp he
      obtain ⟨u,v⟩ := mem_powersetCard.mp (hu m)
      exact mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr
        ⟨by rintro rfl; contradiction,u hz⟩,v⟩
    have ce := card_erase_of_mem hx
    have test' : s*r*r*((S.erase x).card-2).choose (r-2) + D ≤
        ((S.erase x).card-s).choose (r-1) := by
      rw [show (S.erase x).card-s = S.card-(s+1) by omega]
      exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right r (Nat.mul_le_mul_right r (Nat.le_succ s))) (Nat.choose_le_choose (r-2) (by omega))) (le_refl D)).trans test
    rcases ih (by omega) ug small test' with ⟨C,sc,cc,cov⟩|b
    · left
      have n : x ∉ C := fun h => (mem_erase.mp (sc h)).1 rfl
      refine ⟨insert x C,insert_subset hx (sc.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem n,cc],?_⟩
      intro e he
      refine mem_sdiff.mpr ⟨hu he,fun bad => ?_⟩
      obtain ⟨u,v⟩ := mem_powersetCard.mp bad
      have nx : x ∉ e := fun m => (mem_sdiff.mp (u m)).2 (mem_insert_self _ _)
      apply (mem_sdiff.mp (cov (mem_filter.mpr ⟨he,nx⟩))).2
      refine mem_powersetCard.mpr ⟨?_,v⟩
      intro y hy
      obtain ⟨a,p⟩ := mem_sdiff.mp (u hy)
      simp only [mem_insert,not_or] at p
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨p.1,a⟩,p.2⟩
    · right
      have a := link ((filter_subset (fun e => x ∈ e) F).trans hu) hx
        (fun _ h => (mem_filter.mp h).2)
      have c := card_filter_add_card_filter_not (s := F) (fun e => x ∈ e)
      rw [ce,show S.card-1-s = S.card-(s+1) by omega] at b
      unfold G at b
      rw [step (n := S.card) (by omega) (show 0 < r by omega)]
      omega

private theorem gradient (n a b : ℕ) (ha : 0 < a) (hb : b ≤ n) :
    n.choose a ≤ (n-b).choose a + b*(n-1).choose (a-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have u := ih (by omega)
    rw [step (n := n-b) (by omega) ha,show n-b-1 = n-(b+1) by omega] at u
    have := Nat.choose_le_choose (a-1) (show n-(b+1) ≤ n-1 by omega)
    rw [Nat.succ_mul]
    omega

/-- Explicit sufficient range for a positive gap, without a binomial test. -/
theorem numerical {n : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : r ≤ n)
    (large : (s*r*r+s-1)*(r-1) < n-1) :
    s*r*r*(n-2).choose (r-2) + 1 ≤ (n-s).choose (r-1) := by
  have h := Nat.mul_le_mul_left (s*r*r+s-1) (show 1 ≤ r-1 by omega)
  rw [Nat.mul_one] at h
  have u := gradient (n-1) (r-1) (s-1) (by omega) (by omega)
  rw [show n-1-(s-1) = n-s by omega,show n-1-1 = n-2 by omega,
    show r-1-1 = r-2 by omega] at u
  have a := Nat.add_one_mul_choose_eq (n-2) (r-2)
  rw [show n-2+1 = n-1 by omega,show r-2+1 = r-1 by omega] at a
  have v := Nat.mul_lt_mul_of_pos_right large (Nat.choose_pos (n := n-2) (k := r-2) (by omega))
  rw [a,show s*r*r+s-1 = s*r*r+(s-1) by omega,Nat.mul_assoc,
    Nat.mul_comm (r-1),← Nat.mul_assoc] at v
  have z := Nat.lt_of_mul_lt_mul_right v
  rw [Nat.add_mul] at z
  omega

theorem sharp (hr : 2 ≤ r) (hs : s ≤ S.card)
    (hu : F ⊆ S.powersetCard r) (hf : MatchingBound F s)
    (test : s*r*r*(S.card-2).choose (r-2) < (S.card-s).choose (r-1)) :
    F.card ≤ S.card.choose r - (S.card-s).choose r ∧
    (F.card = S.card.choose r - (S.card-s).choose r ↔
      ∃ C ⊆ S, C.card = s ∧ F = star S C r) := by
  have a := gap (D := 1) hr hs hu hf test
  constructor
  · rcases a with ⟨C,sub,c,b⟩|g
    · have l := card_le_card b
      rwa [size sub,c] at l
    · omega
  constructor
  · intro e
    rcases a with ⟨C,sub,c,b⟩|g
    · exact ⟨C,sub,c,eq_of_subset_of_card_le b (by rw [size sub,c,e])⟩
    · omega
  · rintro ⟨C,sub,c,rfl⟩
    rw [size sub,c]

theorem large_range (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : r ≤ S.card)
    (large : (s*r*r+s-1)*(r-1) < S.card-1)
    (hu : F ⊆ S.powersetCard r) (hf : MatchingBound F s) :
    F.card ≤ S.card.choose r - (S.card-s).choose r ∧
    (F.card = S.card.choose r - (S.card-s).choose r ↔
      ∃ C ⊆ S, C.card = s ∧ F = star S C r) := by
  have h := Nat.mul_le_mul_left (s*r*r+s-1) (show 1 ≤ r-1 by omega)
  rw [Nat.mul_one] at h
  exact sharp hr (by omega) hu hf (numerical hr hs hn large)

theorem maximum (hr : 2 ≤ r) (hs : s ≤ S.card)
    (test : s*r*r*(S.card-2).choose (r-2) < (S.card-s).choose (r-1)) :
    IsGreatest {q : ℕ | ∃ F : Finset (Finset α), F ⊆ S.powersetCard r ∧
      MatchingBound F s ∧ F.card = q} (S.card.choose r - (S.card-s).choose r) := by
  obtain ⟨C,sub,c⟩ := exists_subset_card_eq hs
  refine ⟨⟨star S C r,sdiff_subset,c ▸ admissible S C r,by rw [size sub,c]⟩,?_⟩
  rintro _ ⟨F,hu,hf,rfl⟩
  exact (sharp hr hs hu hf test).1

end FarEMC

#print axioms FarEMC.gap
#print axioms FarEMC.sharp
#print axioms FarEMC.large_range
#print axioms FarEMC.maximum
