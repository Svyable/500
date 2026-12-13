import Five

/-! Local certificates extracted from the two designs passing the spread
test. For each, only 37 lines are needed, regardless of the other 93. -/
namespace ProofAtlas500.Plane12.Five
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
variable {P : Type} [DecidableEq P]

private theorem reject (K : Design P) (W : List (Finset ℕ))
    (e : ℕ → P) (inj : Set.InjOn e ↑(range 40))
    (h : ∀ L ∈ W, L.image e ∈ K.lines) (B : Finset ℕ)
    (F : Finset (Finset ℕ)) (T : Finset (Finset P))
    (all : ∀ A, A ∈ T ↔ K.Flat A)
    (cert : B ∈ W ∧ F.card = 3 ∧ ∀ A ∈ F, B ⊆ A ∧ A.card = 13 ∧ A ⊆ range 40 ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ L ∈ W, x ∈ L ∧ y ∈ L ∧ L ⊆ A) :
    ¬ K.BoundedLines T := by
  intro cap
  have sub : F.image (Finset.image e) ⊆ T.filter fun A => B.image e ⊆ A := by
    intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨ba,sz,bd,joins⟩ := cert.2.2 A ha
    have inside : A.image e ⊆ K.X := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < A.card by omega) x
      obtain ⟨L,hl,xl,_⟩ := joins x hx y hy (Ne.symm ne)
      exact K.inside _ (h L hl) (mem_image_of_mem e xl)
    refine mem_filter.mpr ⟨(all _).mpr ⟨inside,
      by rw [card_image_of_injOn (inj.mono (coe_subset.mpr bd)),sz],?_⟩,image_subset_image ba⟩
    intro L hl two
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (L ∩ A.image e).card)
    obtain ⟨y,hy,ne⟩ := exists_mem_ne two x
    obtain ⟨xl,xa⟩ := mem_inter.mp hx
    obtain ⟨yl,ya⟩ := mem_inter.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp xa
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ya
    obtain ⟨M,hm,ym,xm,ma⟩ := joins v hv u hu (fun eq => ne (congrArg e eq))
    obtain ⟨_,_,uniq⟩ := K.join _ (inside ya) _ (inside xa) ne
    rw [(uniq L ⟨hl,yl,xl⟩).trans
      (uniq _ ⟨h M hm,mem_image_of_mem e ym,mem_image_of_mem e xm⟩).symm]
    exact image_subset_image ma
  have bad := (card_le_card sub).trans (cap _ (h B cert.1))
  have cut {A : Finset ℕ} (ha : A ∈ F) : (range 40).filter (fun i => e i ∈ A.image e) = A := by
    have bd := (cert.2.2 A ha).2.2.1
    ext i
    constructor
    · intro h
      obtain ⟨hi,h⟩ := mem_filter.mp h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact inj (bd hj) hi eq ▸ hj
    · exact fun hi => mem_filter.mpr ⟨bd hi,mem_image_of_mem _ hi⟩
  have uniq : Set.InjOn (Finset.image e) ↑F := by
    intro A ha C hc eq
    exact (cut ha).symm.trans (by rw [eq,cut hc])
  rw [card_image_of_injOn uniq,cert.2.1] at bad
  omega

def witness0 : List (Finset ℕ) := [
  {0,7,21,22},
  {0,8,24,25},
  {0,9,27,28},
  {0,19,38,39},
  {1,2,7,13},
  {1,3,8,14},
  {1,9,30,31},
  {1,15,19,29},
  {2,3,9,15},
  {2,8,29,31},
  {2,14,19,30},
  {3,7,29,30},
  {3,13,19,31},
  {4,5,7,16},
  {4,6,8,17},
  {4,9,33,34},
  {4,18,19,32},
  {5,6,9,18},
  {5,8,32,34},
  {5,17,19,33},
  {6,7,32,33},
  {6,16,19,34},
  {7,8,9,19},
  {7,14,15,31},
  {7,17,18,34},
  {7,24,27,39},
  {7,25,28,38},
  {8,13,15,30},
  {8,16,18,33},
  {8,21,28,39},
  {8,22,27,38},
  {9,13,14,29},
  {9,16,17,32},
  {9,21,24,38},
  {9,22,25,39},
  {19,21,25,27},
  {19,22,24,28}]

theorem reject0 (K : Design P) (e : ℕ → P) (inj : Set.InjOn e ↑(range 40))
    (h : ∀ L ∈ witness0, L.image e ∈ K.lines)
    (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A) : ¬ K.BoundedLines T := by
  apply reject K witness0 e inj h {7,8,9,19}
    {{0,7,8,9,19,21,22,24,25,27,28,38,39},{1,2,3,7,8,9,13,14,15,19,29,30,31},{4,5,6,7,8,9,16,17,18,19,32,33,34}} T all
  decide +kernel

def witness1 : List (Finset ℕ) := [
  {0,4,13,14},
  {0,5,15,16},
  {0,6,17,18},
  {0,22,29,30},
  {1,2,4,19},
  {1,3,5,20},
  {1,6,31,32},
  {1,21,22,33},
  {2,3,6,21},
  {2,5,31,33},
  {2,20,22,32},
  {3,4,32,33},
  {3,19,22,31},
  {4,5,6,22},
  {4,7,9,24},
  {4,11,36,38},
  {4,15,17,30},
  {4,16,18,29},
  {4,20,21,31},
  {4,26,28,34},
  {5,7,11,26},
  {5,9,34,38},
  {5,13,18,30},
  {5,14,17,29},
  {5,19,21,32},
  {5,24,28,36},
  {6,7,34,36},
  {6,9,11,28},
  {6,13,15,29},
  {6,14,16,30},
  {6,19,20,33},
  {6,24,26,38},
  {7,22,28,38},
  {9,22,26,36},
  {11,22,24,34},
  {13,16,17,22},
  {14,15,18,22}]

theorem reject1 (K : Design P) (e : ℕ → P) (inj : Set.InjOn e ↑(range 40))
    (h : ∀ L ∈ witness1, L.image e ∈ K.lines)
    (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A) : ¬ K.BoundedLines T := by
  apply reject K witness1 e inj h {4,5,6,22}
    {{0,4,5,6,13,14,15,16,17,18,22,29,30},{1,2,3,4,5,6,19,20,21,22,31,32,33},{4,5,6,7,9,11,22,24,26,28,34,36,38}} T all
  decide +kernel

/-- Exact finite target for the search. No bound on unselected flats is assumed. -/
def Classification (K : Design P) : Prop :=
  ∀ U : Finset (Finset P), (∀ A ∈ U, K.Flat A) → K.BoundedLines U →
    U.card = 5 → K.PairExtension →
    ∃ e : ℕ → P, Set.InjOn e ↑(range 40) ∧
      ((∀ L ∈ witness0, L.image e ∈ K.lines) ∨
       (∀ L ∈ witness1, L.image e ∈ K.lines))

theorem exclusion (K : Design P) (step : Classification K) : K.FiveExclusion := by
  intro T all cap U sub five ext
  have bound : K.BoundedLines U := by
    intro L hl
    apply le_trans _ (cap L hl)
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨sub (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  obtain ⟨e,inj,h|h⟩ := step U (fun A ha => (all A).mp (sub ha)) bound five ext
  · exact reject0 K e inj h T all cap
  · exact reject1 K e inj h T all cap

theorem four (K : Design P) (H : K.Ambient) (step : Classification K)
    (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A)
    (cap : K.BoundedLines T) : T.card ≤ 4 :=
  K.four_of_exclusion H (exclusion K step) T all cap

#print axioms reject0
#print axioms reject1
#print axioms exclusion
#print axioms four
end ProofAtlas500.Plane12.Five
