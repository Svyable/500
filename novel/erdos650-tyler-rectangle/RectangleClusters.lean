import DominoActualReplay
import TylerReplay

/-! # One-shot paired rectangle clusters
Phase one takes the fixed-side union closure of all rectangle blocks. Sharing
one edge while changing both sides is killed by the seven-row domino. The
second phase can test two terminal blocks with different fixed sides only
once: a shared-vertex interface or a disjoint-center interface already exceeds
fifteen actual marks. Thus no iterative large-cluster catalogue is needed.
The arithmetic interfaces below are independent of common-origin fidelity;
the final consumer reinstates it. -/
namespace Tyler650.Domino
open Finset Tyler650.WindowSymmetry Tyler650.ThreeMiddle

/-- Two shifts associated with a positive gap force the other two points to
lie strictly below the smaller point in the given pair. -/
theorem positive_shift_pair {a b c d u : ℤ} (hab : a < b) (hcd : c < d) (hu : 0 < u)
    (h1 : a-2*u∈({a,b,c,d}:Finset ℤ))
    (h2 : ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*a-u) :
    a-2*u=c ∧ 2*d=2*a-u := by
  obtain ⟨z,hz,he⟩ := h2
  simp only [mem_insert,mem_singleton] at h1 hz
  rcases h1 with h|h|h|h <;> rcases hz with k|k|k|k <;> omega

theorem negative_shift_pair {a b c d u : ℤ} (hab : a < b) (hcd : c < d) (hu : u<0)
    (h1 : b-2*u∈({a,b,c,d}:Finset ℤ))
    (h2 : ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*b-u) :
    b-2*u=d ∧ 2*c=2*b-u := by
  obtain ⟨z,hz,he⟩ := h2
  simp only [mem_insert,mem_singleton] at h1 hz
  rcases h1 with h|h|h|h <;> rcases hz with k|k|k|k <;> omega

/-- The exact four-point shift interface cannot support both rectangles on
only four outer marks on each side. The two shifts have ratio four. -/
theorem four_shift_false {a b c d u v : ℤ} (hab : a < b) (hcd : c < d)
    (hu : u≠0) (hv : v≠0)
    (hP : ∀ y∈({a,b}:Finset ℤ), y-2*u∈({a,b,c,d}:Finset ℤ) ∧
      ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*y-u)
    (hQ : ∀ y∈({c,d}:Finset ℤ), y-2*v∈({a,b,c,d}:Finset ℤ) ∧
      ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*y-v) : False := by
  have swapSet : ({a,b,c,d}:Finset ℤ)={c,d,a,b} := by
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  have positiveCase (a b c d u v : ℤ) (hab : a < b) (hcd : c < d)
      (hu : 0 < u) (hv : v≠0)
      (hP : ∀ y∈({a,b}:Finset ℤ), y-2*u∈({a,b,c,d}:Finset ℤ) ∧
        ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*y-u)
      (hQ : ∀ y∈({c,d}:Finset ℤ), y-2*v∈({a,b,c,d}:Finset ℤ) ∧
        ∃ z∈({a,b,c,d}:Finset ℤ), 2*z=2*y-v) : False := by
    have hs : ({a,b,c,d}:Finset ℤ)={c,d,a,b} := by
      ext x
      simp only [mem_insert,mem_singleton]
      tauto
    have hpa := hP a (by simp)
    have hpa' := positive_shift_pair hab hcd hu hpa.1 hpa.2
    by_cases hvp : 0 < v
    · have hqc := hQ c (by simp)
      rw [hs] at hqc
      have hqc' := positive_shift_pair hcd hab hvp hqc.1 hqc.2
      omega
    · have hvn : v<0 := by omega
      have hqd := hQ d (by simp)
      rw [hs] at hqd
      have hqd' := negative_shift_pair hcd hab hvn hqd.1 hqd.2
      obtain ⟨z,hz,he⟩ := (hP b (by simp)).2
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> omega
  rcases lt_or_gt_of_ne hu with hun|hup
  · rcases lt_or_gt_of_ne hv with hvn|hvp
    · have hpb := hP b (by simp)
      have hpb' := negative_shift_pair hab hcd hun hpb.1 hpb.2
      have hqd := hQ d (by simp)
      rw [swapSet] at hqd
      have hqd' := negative_shift_pair hcd hab hvn hqd.1 hqd.2
      omega
    · exact positiveCase c d a b v u hcd hab hvp hu
        (by intro y hy; rw [←swapSet]; exact hQ y hy)
        (by intro y hy; rw [←swapSet]; exact hP y hy)
  · exact positiveCase a b c d u v hab hcd hup hv hP hQ

/-- Exact shared-vertex interface: the four common-center corner marks consume
four places on each outer side. Saturating both is impossible by the shift
obstruction, so one side must pay a fifth mark. -/
theorem shared_vertex_outer_ge9 {L R : Finset ℤ} {c u v p q r s : ℤ}
    (hpq : p < q) (hrs : r < s) (hu : u≠c) (hv : v≠c)
    (hpr : p≠r) (hps : p≠s) (hqr : q≠r) (hqs : q≠s)
    (hCommon : ∀ b∈({p,q,r,s}:Finset ℤ), 2*c-b∈L ∧ 2*b-c∈R)
    (hP : ∀ b∈({p,q}:Finset ℤ), 2*u-b∈L ∧ 2*b-u∈R)
    (hQ : ∀ b∈({r,s}:Finset ℤ), 2*v-b∈L ∧ 2*b-v∈R) :
    9 ≤ L.card+R.card := by
  classical
  let B : Finset ℤ := {p,q,r,s}
  let L0 := B.image fun b => 2*c-b
  let R0 := B.image fun b => 2*b-c
  have hB : B.card=4 := by
    simp [B,Finset.card_insert_of_notMem,ne_of_lt hpq,ne_of_lt hrs,hpr,hps,hqr,hqs]
  have hLI : Function.Injective fun b : ℤ => 2*c-b := by intro a b h; change 2*c-a=2*c-b at h; omega
  have hRI : Function.Injective fun b : ℤ => 2*b-c := by intro a b h; change 2*a-c=2*b-c at h; omega
  have hL0 : L0.card=4 := by rw [show L0.card=B.card by exact card_image_of_injective _ hLI,hB]
  have hR0 : R0.card=4 := by rw [show R0.card=B.card by exact card_image_of_injective _ hRI,hB]
  have hLS : L0⊆L := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (hCommon b hb).1
  have hRS : R0⊆R := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (hCommon b hb).2
  by_contra! hn
  have hl := card_le_card hLS
  have hr := card_le_card hRS
  have hLe : L0=L := eq_of_subset_of_card_le hLS (by omega)
  have hRe : R0=R := eq_of_subset_of_card_le hRS (by omega)
  have shift (a b : ℤ) (hL : 2*a-b∈L) (hR : 2*b-a∈R) :
      b-2*(a-c)∈B ∧ ∃ z∈B, 2*z=2*b-(a-c) := by
    rw [←hLe] at hL
    rw [←hRe] at hR
    obtain ⟨l,hl,heL⟩ := mem_image.mp hL
    obtain ⟨r,hr,heR⟩ := mem_image.mp hR
    refine ⟨?_,r,hr,by omega⟩
    rw [show b-2*(a-c)=l by omega]
    exact hl
  exact four_shift_false hpq hrs (by omega : u-c≠0) (by omega : v-c≠0)
    (fun b hb => shift u b (hP b hb).1 (hP b hb).2)
    (fun b hb => shift v b (hQ b hb).1 (hQ b hb).2)

structure Rect where
  low : Finset ℤ
  high : Finset ℤ
  deriving DecidableEq

def Rect.Realized (S : Finset ℕ) (N : ℕ) (k : ℤ) (t : Bool) (r : Rect) : Prop :=
  r.low.card=2 ∧ r.high.card=2 ∧
  ∀ a∈r.low, ∀ b∈r.high, ∃ d : ℕ, DoubleRow S N d k t a b

def Rect.leftCorners (r : Rect) : Finset ℤ :=
  (r.low×ˢr.high).image fun p => 2*p.1-p.2
def Rect.rightCorners (r : Rect) : Finset ℤ :=
  (r.low×ˢr.high).image fun p => 2*p.2-p.1
def Rect.centers (r : Rect) : Finset ℤ := r.low∪r.high

theorem double_straddle {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool} {a b : ℤ}
    (h : DoubleRow S N d k t a b) : 2*a≤3*(N:ℤ) ∧ 3*(N:ℤ)<2*b := by
  have hc := double_corner h
  have hl := (mem_filter.mp hc.1).2
  have hr := (mem_filter.mp hc.2).2
  have ha := (mem_filter.mp h.2.2.2.1).2.1
  have hb := (mem_filter.mp h.2.2.2.2.1).2.2
  omega

theorem realized_low {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) {a : ℤ} (ha : a∈r.low) :
    a∈middlePool S N k (phaseLength N t) ∧ 2*a≤3*(N:ℤ) := by
  have hc := hr.2.1
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < r.high.card by omega)
  obtain ⟨d,hd⟩ := hr.2.2 a ha b hb
  exact ⟨hd.2.2.2.1,(double_straddle hd).1⟩

theorem realized_high {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) {b : ℤ} (hb : b∈r.high) :
    b∈middlePool S N k (phaseLength N t) ∧ 3*(N:ℤ)<2*b := by
  have hc := hr.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < r.low.card by omega)
  obtain ⟨d,hd⟩ := hr.2.2 a ha b hb
  exact ⟨hd.2.2.2.2.1,(double_straddle hd).2⟩

theorem realized_sides_disjoint {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hr : r.Realized S N k t) (hs : s.Realized S N k t) : Disjoint r.low s.high :=
  disjoint_left.mpr (by
    intro y hy hz
    have h1 := (realized_low hr hy).2
    have h2 := (realized_high hs hz).2
    omega)

theorem realized_center_card {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) : r.centers.card=4 := by
  rw [Rect.centers,card_union_of_disjoint (realized_sides_disjoint hr hr),hr.1,hr.2.1]

theorem realized_center_sub {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) : r.centers⊆middlePool S N k (phaseLength N t) := by
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact (realized_low hr h).1
  · exact (realized_high hr h).1

theorem realized_corner_sub {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) :
    r.leftCorners⊆leftPool S N k (phaseLength N t) ∧
      r.rightCorners⊆rightPool S N k (phaseLength N t) := by
  constructor
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨d,hd⟩ := hr.2.2 p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
    exact (double_corner hd).1
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨d,hd⟩ := hr.2.2 p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
    exact (double_corner hd).2

theorem pair_sorted {P : Finset ℤ} (h : P.card=2) :
    ∃ a b : ℤ, a < b ∧ P={a,b} := by
  classical
  let e := P.orderEmbOfFin h
  let a := e 0
  let b := e 1
  have hab : a < b := e.strictMono (by decide : (0:Fin 2)<1)
  refine ⟨a,b,hab,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> exact P.orderEmbOfFin_mem h _
  · rw [h,card_insert_of_notMem (by simp [ne_of_lt hab]),card_singleton]

theorem rect_outer_ge7 {r : Rect} (hl : r.low.card=2) (hr : r.high.card=2) :
    7 ≤ r.leftCorners.card+r.rightCorners.card := by
  classical
  obtain ⟨a1,a2,ha,hA⟩ := pair_sorted hl
  obtain ⟨b1,b2,hb,hB⟩ := pair_sorted hr
  let cast : ℤ ↪ ℝ := ⟨fun x => (x:ℝ),by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h⟩
  have hL (a b : ℤ) (ha : a∈r.low) (hb : b∈r.high) :
      2*(a:ℝ)-(b:ℝ)∈r.leftCorners.map cast := by
    refine mem_map.mpr ⟨2*a-b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    change ((2*a-b:ℤ):ℝ)=2*(a:ℝ)-(b:ℝ)
    push_cast
    rfl
  have hR (a b : ℤ) (ha : a∈r.low) (hb : b∈r.high) :
      2*(b:ℝ)-(a:ℝ)∈r.rightCorners.map cast := by
    refine mem_map.mpr ⟨2*b-a,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    change ((2*b-a:ℤ):ℝ)=2*(b:ℝ)-(a:ℝ)
    push_cast
    rfl
  have ha1 : a1∈r.low := by rw [hA]; simp
  have ha2 : a2∈r.low := by rw [hA]; simp
  have hb1 : b1∈r.high := by rw [hB]; simp
  have hb2 : b2∈r.high := by rw [hB]; simp
  have h := Tyler650.rectangle_outer_union_ge_seven
    (show (a1:ℝ)<(a2:ℝ) by exact_mod_cast ha) (show (b1:ℝ)<(b2:ℝ) by exact_mod_cast hb)
    (hL _ _ ha1 hb1) (hL _ _ ha1 hb2) (hL _ _ ha2 hb1) (hL _ _ ha2 hb2)
    (hR _ _ ha1 hb1) (hR _ _ ha1 hb2) (hR _ _ ha2 hb1) (hR _ _ ha2 hb2)
  simpa only [card_map] using h

/-- If both corner sets coincide, their extremal corner pair recovers a
common lower center. No mean or coordinate reconstruction oracle is needed. -/
theorem same_corners_share_low {r s : Rect} (hrL : r.low.card=2) (hrH : r.high.card=2)
    (hsL : s.low.card=2) (hsH : s.high.card=2)
    (hL : r.leftCorners=s.leftCorners) (hR : r.rightCorners=s.rightCorners) :
    ∃ a∈r.low, a∈s.low := by
  classical
  obtain ⟨a,b,hab,hrA⟩ := pair_sorted hrL
  obtain ⟨c,d,hcd,hrB⟩ := pair_sorted hrH
  obtain ⟨p,q,hpq,hsA⟩ := pair_sorted hsL
  obtain ⟨u,v,huv,hsB⟩ := pair_sorted hsH
  have minL {r : Rect} {a b c d : ℤ} (ha : a < b) (hc : c < d)
      (hA : r.low={a,b}) (hB : r.high={c,d}) :
      2*a-d∈r.leftCorners ∧ ∀ y∈r.leftCorners, 2*a-d ≤ y := by
    constructor
    · exact mem_image.mpr ⟨(a,d),mem_product.mpr ⟨by rw [hA]; simp,by rw [hB]; simp⟩,rfl⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have h1 := (mem_product.mp hz).1
      have h2 := (mem_product.mp hz).2
      rw [hA] at h1
      rw [hB] at h2
      simp only [mem_insert,mem_singleton] at h1 h2
      rcases h1 with h|h <;> rcases h2 with h'|h' <;> omega
  have maxR {r : Rect} {a b c d : ℤ} (ha : a < b) (hc : c < d)
      (hA : r.low={a,b}) (hB : r.high={c,d}) :
      2*d-a∈r.rightCorners ∧ ∀ y∈r.rightCorners, y≤2*d-a := by
    constructor
    · exact mem_image.mpr ⟨(a,d),mem_product.mpr ⟨by rw [hA]; simp,by rw [hB]; simp⟩,rfl⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have h1 := (mem_product.mp hz).1
      have h2 := (mem_product.mp hz).2
      rw [hA] at h1
      rw [hB] at h2
      simp only [mem_insert,mem_singleton] at h1 h2
      rcases h1 with h|h <;> rcases h2 with h'|h' <;> omega
  have h1 := minL hab hcd hrA hrB
  have h2 := minL hpq huv hsA hsB
  have h3 := maxR hab hcd hrA hrB
  have h4 := maxR hpq huv hsA hsB
  have hle1 := h1.2 _ (hL.symm ▸ h2.1)
  have hle2 := h2.2 _ (hL ▸ h1.1)
  have hle3 := h3.2 _ (hR.symm ▸ h4.1)
  have hle4 := h4.2 _ (hR ▸ h3.1)
  have he : a=p := by omega
  exact ⟨a,by rw [hrA]; simp,by rw [he,hsA]; simp⟩

/-- One-shot disjoint-center interface: eight distinct middle marks leave
only seven slots outside. Both rectangle corner sets would have to coincide,
forcing a common lower center, contrary to the interface. -/
theorem disjoint_rectangles_ge16 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hN : 0 < N) (hr : r.Realized S N k t) (hs : s.Realized S N k t)
    (hDis : Disjoint r.centers s.centers) :
    16≤(pool S k (phaseLength N t)).card := by
  classical
  let L := leftPool S N k (phaseLength N t)
  let M := middlePool S N k (phaseLength N t)
  let R := rightPool S N k (phaseLength N t)
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  change L.card+M.card+R.card=(pool S k (phaseLength N t)).card at hsum
  have hM : 8 ≤ M.card := by
    have h := card_le_card (union_subset (realized_center_sub hr) (realized_center_sub hs))
    rw [card_union_of_disjoint hDis,realized_center_card hr,realized_center_card hs] at h
    exact h
  have hR7 := rect_outer_ge7 hr.1 hr.2.1
  have hS7 := rect_outer_ge7 hs.1 hs.2.1
  obtain ⟨hrL,hrR⟩ := realized_corner_sub hr
  obtain ⟨hsL,hsR⟩ := realized_corner_sub hs
  change r.leftCorners⊆L at hrL
  change r.rightCorners⊆R at hrR
  change s.leftCorners⊆L at hsL
  change s.rightCorners⊆R at hsR
  have h1 := card_le_card hrL
  have h2 := card_le_card hrR
  have h3 := card_le_card hsL
  have h4 := card_le_card hsR
  by_contra! hn
  have hrLe : r.leftCorners=L := eq_of_subset_of_card_le hrL (by omega)
  have hrRe : r.rightCorners=R := eq_of_subset_of_card_le hrR (by omega)
  have hsLe : s.leftCorners=L := eq_of_subset_of_card_le hsL (by omega)
  have hsRe : s.rightCorners=R := eq_of_subset_of_card_le hsR (by omega)
  obtain ⟨a,ha,hb⟩ := same_corners_share_low hr.1 hr.2.1 hs.1 hs.2.1
    (hrLe.trans hsLe.symm) (hrRe.trans hsRe.symm)
  exact (disjoint_left.mp hDis) (mem_union.mpr (Or.inl ha)) (mem_union.mpr (Or.inl hb))

theorem shared_pair_split {P Q : Finset ℤ} (hP : P.card=2) (hQ : Q.card=2)
    (hne : P≠Q) (hInt : ∃ c∈P, c∈Q) :
    ∃ c u v : ℤ, P={c,u} ∧ Q={c,v} ∧ c≠u ∧ c≠v ∧ u≠v := by
  classical
  obtain ⟨c,hcP,hcQ⟩ := hInt
  have hPE : (P.erase c).card=1 := by rw [card_erase_of_mem hcP,hP]
  have hQE : (Q.erase c).card=1 := by rw [card_erase_of_mem hcQ,hQ]
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<(P.erase c).card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(Q.erase c).card by omega)
  have hcu := (mem_erase.mp hu).1.symm
  have hcv := (mem_erase.mp hv).1.symm
  have hP' : P={c,u} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hcP
      · exact (mem_erase.mp hu).2
    · rw [hP,card_insert_of_notMem (by simp [hcu]),card_singleton]
  have hQ' : Q={c,v} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hcQ
      · exact (mem_erase.mp hv).2
    · rw [hQ,card_insert_of_notMem (by simp [hcv]),card_singleton]
  refine ⟨c,u,v,hP',hQ',hcu,hcv,?_⟩
  intro he
  exact hne (by rw [hP',hQ',he])

/-- Arithmetic and incidence accounting for a vertex-shared gluing. Either
orientation uses the same left/right resource exchange. -/
theorem shared_vertex_pair_charge {L M R P Q U V : Finset ℤ}
    (hP : P.card=2) (hQ : Q.card=2) (hU : U.card=2) (hV : V.card=2)
    (hPQ : P≠Q) (hInt : ∃ c∈P, c∈Q) (hUV : Disjoint U V)
    (hDist : Disjoint (P∪Q) (U∪V))
    (hSub : (P∪Q)∪(U∪V)⊆M)
    (h1 : ∀ a∈P, ∀ b∈U, 2*a-b∈L ∧ 2*b-a∈R)
    (h2 : ∀ a∈Q, ∀ b∈V, 2*a-b∈L ∧ 2*b-a∈R) :
    16 ≤ L.card+M.card+R.card := by
  classical
  obtain ⟨c,u,v,hP',hQ',hcu,hcv,huv⟩ := shared_pair_split hP hQ hPQ hInt
  obtain ⟨p,q,hpq,hU'⟩ := pair_sorted hU
  obtain ⟨r,s,hrs,hV'⟩ := pair_sorted hV
  have hcP : c∈P := by rw [hP']; simp
  have hcQ : c∈Q := by rw [hQ']; simp
  have huP : u∈P := by rw [hP']; simp
  have hvQ : v∈Q := by rw [hQ']; simp
  have hpU : p∈U := by rw [hU']; simp
  have hqU : q∈U := by rw [hU']; simp
  have hrV : r∈V := by rw [hV']; simp
  have hsV : s∈V := by rw [hV']; simp
  have hpr : p≠r := by intro h; exact (disjoint_left.mp hUV) hpU (h.symm ▸ hrV)
  have hps : p≠s := by intro h; exact (disjoint_left.mp hUV) hpU (h.symm ▸ hsV)
  have hqr : q≠r := by intro h; exact (disjoint_left.mp hUV) hqU (h.symm ▸ hrV)
  have hqs : q≠s := by intro h; exact (disjoint_left.mp hUV) hqU (h.symm ▸ hsV)
  have hCommon : ∀ b∈({p,q,r,s}:Finset ℤ), 2*c-b∈L ∧ 2*b-c∈R := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · exact h1 c hcP _ hpU
    · exact h1 c hcP _ hqU
    · exact h2 c hcQ _ hrV
    · exact h2 c hcQ _ hsV
  have hPcorn : ∀ b∈({p,q}:Finset ℤ), 2*u-b∈L ∧ 2*b-u∈R := by
    intro b hb
    exact h1 u huP b (hU'.symm ▸ hb)
  have hQcorn : ∀ b∈({r,s}:Finset ℤ), 2*v-b∈L ∧ 2*b-v∈R := by
    intro b hb
    exact h2 v hvQ b (hV'.symm ▸ hb)
  have hOuter := shared_vertex_outer_ge9 hpq hrs hcu.symm hcv.symm hpr hps hqr hqs hCommon hPcorn hQcorn
  have hPQcard : (P∪Q).card=3 := by
    have hEq : P∪Q={c,u,v} := by
      rw [hP',hQ']
      ext y
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    rw [hEq]
    simp [Finset.card_insert_of_notMem,hcu,hcv,huv]
  have hUVcard : (U∪V).card=4 := by rw [card_union_of_disjoint hUV,hU,hV]
  have hM := card_le_card hSub
  rw [card_union_of_disjoint hDist,hPQcard,hUVcard] at hM
  omega

theorem realized_corner_data {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r : Rect}
    (hr : r.Realized S N k t) :
    ∀ a∈r.low, ∀ b∈r.high,
      2*a-b∈leftPool S N k (phaseLength N t) ∧
      2*b-a∈rightPool S N k (phaseLength N t) := by
  intro a ha b hb
  obtain ⟨d,hd⟩ := hr.2.2 a ha b hb
  exact double_corner hd

theorem realized_union_disjoint {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hr : r.Realized S N k t) (hs : s.Realized S N k t) :
    Disjoint (r.low∪s.low) (r.high∪s.high) := by
  apply disjoint_left.mpr
  intro y hy hz
  rcases mem_union.mp hy with h|h <;> rcases mem_union.mp hz with h'|h'
  · exact (disjoint_left.mp (realized_sides_disjoint hr hr)) h h'
  · exact (disjoint_left.mp (realized_sides_disjoint hr hs)) h h'
  · exact (disjoint_left.mp (realized_sides_disjoint hs hr)) h h'
  · exact (disjoint_left.mp (realized_sides_disjoint hs hs)) h h'

theorem realized_union_sub {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hr : r.Realized S N k t) (hs : s.Realized S N k t) :
    (r.low∪s.low)∪(r.high∪s.high)⊆middlePool S N k (phaseLength N t) := by
  intro y hy
  rcases mem_union.mp hy with h|h
  · rcases mem_union.mp h with h|h
    · exact (realized_low hr h).1
    · exact (realized_low hs h).1
  · rcases mem_union.mp h with h|h
    · exact (realized_high hr h).1
    · exact (realized_high hs h).1

theorem shared_low_ge16 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hN : 0 < N) (hr : r.Realized S N k t) (hs : s.Realized S N k t)
    (hne : r.low≠s.low) (hInt : ∃ a∈r.low, a∈s.low)
    (hDis : Disjoint r.high s.high) : 16≤(pool S k (phaseLength N t)).card := by
  have h := shared_vertex_pair_charge hr.1 hs.1 hr.2.1 hs.2.1 hne hInt hDis
    (realized_union_disjoint hr hs) (realized_union_sub hr hs) (realized_corner_data hr) (realized_corner_data hs)
  rw [split_pool_card hN] at h
  exact h

theorem shared_high_ge16 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hN : 0 < N) (hr : r.Realized S N k t) (hs : s.Realized S N k t)
    (hne : r.high≠s.high) (hInt : ∃ b∈r.high, b∈s.high)
    (hDis : Disjoint r.low s.low) : 16≤(pool S k (phaseLength N t)).card := by
  have hsub : (r.high∪s.high)∪(r.low∪s.low)⊆middlePool S N k (phaseLength N t) := by
    rw [union_comm]
    exact realized_union_sub hr hs
  have h := shared_vertex_pair_charge hr.2.1 hs.2.1 hr.1 hs.1 hne hInt hDis
    (realized_union_disjoint hr hs).symm hsub
    (fun b hb a ha => (realized_corner_data hr a ha b hb).symm)
    (fun b hb a ha => (realized_corner_data hs a ha b hb).symm)
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  omega

/-- Crossing two independently changed sides along one common edge is exactly
the seven-row domino. The cluster merge is therefore forbidden below 16. -/
theorem shared_edge_ge16 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hN : 0 < N) (hr : r.Realized S N k t) (hs : s.Realized S N k t)
    (hL : r.low≠s.low) (hR : r.high≠s.high)
    (hIL : ∃ a∈r.low, a∈s.low) (hIR : ∃ b∈r.high, b∈s.high) :
    16≤(pool S k (phaseLength N t)).card := by
  obtain ⟨a,u,v,hA,hA',hau,hav,huv⟩ := shared_pair_split hr.1 hs.1 hL hIL
  obtain ⟨b,p,q,hB,hB',hbp,hbq,hpq⟩ := shared_pair_split hr.2.1 hs.2.1 hR hIR
  let aa : Fin 3→ℤ := ![a,u,v]
  let bb : Fin 3→ℤ := ![b,p,q]
  have ha : Function.Injective aa := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [aa]
  have hb : Function.Injective bb := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [bb]
  have hAm (i : Fin 3) : aa i∈r.low∪s.low := by
    fin_cases i <;> simp [aa,hA,hA']
  have hBm (j : Fin 3) : bb j∈r.high∪s.high := by
    fin_cases j <;> simp [bb,hB,hB']
  have hab (i j : Fin 3) : aa i≠bb j := by
    intro h
    exact (disjoint_left.mp (realized_union_disjoint hr hs)) (hAm i) (h.symm ▸ hBm j)
  apply normalized_domino_ge16 hN aa bb ha hb hab
  intro i
  fin_cases i
  · exact hr.2.2 a (by rw [hA]; simp) b (by rw [hB]; simp)
  · exact hr.2.2 u (by rw [hA]; simp) b (by rw [hB]; simp)
  · exact hr.2.2 a (by rw [hA]; simp) p (by rw [hB]; simp)
  · exact hr.2.2 u (by rw [hA]; simp) p (by rw [hB]; simp)
  · exact hs.2.2 v (by rw [hA']; simp) b (by rw [hB']; simp)
  · exact hs.2.2 a (by rw [hA']; simp) q (by rw [hB']; simp)
  · exact hs.2.2 v (by rw [hA']; simp) q (by rw [hB']; simp)

theorem intersect_of_not_disjoint {P Q : Finset ℤ} (h : ¬Disjoint P Q) :
    ∃ c∈P, c∈Q := by
  classical
  by_contra! hn
  exact h (disjoint_left.mpr (fun c hc hd => hn c hc hd))

/-- Exact second-phase pairing interface: two rectangles with both side sets
different cannot be retained together below sixteen marks. Every overlap
type is discharged, without a repeated merge or a generic matching oracle. -/
theorem one_shot_pair_charge {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool} {r s : Rect}
    (hN : 0 < N) (hr : r.Realized S N k t) (hs : s.Realized S N k t)
    (hL : r.low≠s.low) (hR : r.high≠s.high) :
    16≤(pool S k (phaseLength N t)).card := by
  classical
  by_cases hl : Disjoint r.low s.low
  · by_cases hh : Disjoint r.high s.high
    · apply disjoint_rectangles_ge16 hN hr hs
      apply disjoint_left.mpr
      intro y hy hz
      rcases mem_union.mp hy with h|h <;> rcases mem_union.mp hz with h'|h'
      · exact (disjoint_left.mp hl) h h'
      · exact (disjoint_left.mp (realized_sides_disjoint hr hs)) h h'
      · exact (disjoint_left.mp (realized_sides_disjoint hs hr)) h' h
      · exact (disjoint_left.mp hh) h h'
    · exact shared_high_ge16 hN hr hs hR (intersect_of_not_disjoint hh) hl
  · by_cases hh : Disjoint r.high s.high
    · exact shared_low_ge16 hN hr hs hL (intersect_of_not_disjoint hl) hh
    · exact shared_edge_ge16 hN hr hs hL hR (intersect_of_not_disjoint hl) (intersect_of_not_disjoint hh)

/-- Catalogue closure: every realized rectangle in a below-16 pool belongs to
one fixed-side cluster. Union the other side once; every cross edge already
has a full certified middle-double row. -/
theorem rectangle_cluster_closure {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (F : Finset Rect) (hN : 0 < N) (hPool : (pool S k (phaseLength N t)).card≤15)
    (hF : ∀ r∈F, r.Realized S N k t) :
    (∃ A : Finset ℤ, (∀ r∈F, r.low=A) ∧
      ∀ a∈A, ∀ b∈F.biUnion Rect.high, ∃ d : ℕ, DoubleRow S N d k t a b) ∨
    (∃ B : Finset ℤ, (∀ r∈F, r.high=B) ∧
      ∀ b∈B, ∀ a∈F.biUnion Rect.low, ∃ d : ℕ, DoubleRow S N d k t a b) := by
  classical
  have hp (r s : Rect) (hr : r∈F) (hs : s∈F) : r.low=s.low ∨ r.high=s.high := by
    by_contra! h
    have hh := one_shot_pair_charge hN (hF r hr) (hF s hs) h.1 h.2
    omega
  have hFixed : (∃ A : Finset ℤ, ∀ r∈F, r.low=A) ∨
      (∃ B : Finset ℤ, ∀ r∈F, r.high=B) := by
    by_cases h : F.Nonempty
    · obtain ⟨r,hr⟩ := h
      by_cases ha : ∀ s∈F, s.low=r.low
      · exact Or.inl ⟨r.low,ha⟩
      · push Not at ha
        obtain ⟨s,hs,hne⟩ := ha
        have hB := (hp s r hs hr).resolve_left hne
        refine Or.inr ⟨r.high,?_⟩
        intro q hq
        rcases hp q r hq hr with h|h
        · rcases hp q s hq hs with h'|h'
          · exact (hne (h'.symm.trans h)).elim
          · exact h'.trans hB
        · exact h
    · exact Or.inl ⟨∅,fun r hr => (h ⟨r,hr⟩).elim⟩
  rcases hFixed with ⟨A,hA⟩|⟨B,hB⟩
  · refine Or.inl ⟨A,hA,?_⟩
    intro a ha b hb
    obtain ⟨r,hr,hb⟩ := mem_biUnion.mp hb
    exact (hF r hr).2.2 a ((hA r hr).symm ▸ ha) b hb
  · refine Or.inr ⟨B,hB,?_⟩
    intro b hb a ha
    obtain ⟨r,hr,ha⟩ := mem_biUnion.mp ha
    exact (hF r hr).2.2 a ha b ((hB r hr).symm ▸ hb)

/-- A finite terminal family has already merged every common-side block.
The exact unmatched-pair condition is ordinary one-shot maximality, not a
recursive merge rule. Since any admissible pair costs sixteen marks, the
matching is empty in a below-16 pool and maximality leaves at most one block. -/
def Terminal (F : Finset Rect) : Prop :=
  ∀ r∈F, ∀ s∈F, r≠s → r.low≠s.low ∧ r.high≠s.high

def Pairing (F : Finset Rect) (E : Finset (Rect×Rect)) : Prop :=
  (∀ p∈E, p.1∈F ∧ p.2∈F ∧ p.1.low≠p.2.low ∧ p.1.high≠p.2.high) ∧
  (∀ p∈E, ∀ q∈E, p≠q → p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2) ∧
  (∀ r∈F, ∀ s∈F, r.low≠s.low → r.high≠s.high →
    (∃ p∈E, r=p.1 ∨ r=p.2) ∨ (∃ p∈E, s=p.1 ∨ s=p.2))

def PartialPairing (F : Finset Rect) (E : Finset (Rect×Rect)) : Prop :=
  (∀ p∈E, p.1∈F ∧ p.2∈F ∧ p.1.low≠p.2.low ∧ p.1.high≠p.2.high) ∧
  (∀ p∈E, ∀ q∈E, p≠q → p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2)

/-- Finite maximality is an existence theorem here, not an assumed catalogue
condition. Maximize the number of disjoint exact-interface pairs once. -/
theorem one_shot_pairing_exists (F : Finset Rect) : ∃ E, Pairing F E := by
  classical
  let legal := (F×ˢF).filter fun p => p.1.low≠p.2.low ∧ p.1.high≠p.2.high
  let candidates := legal.powerset.filter fun E => PartialPairing F E
  have hEmpty : ∅∈candidates := by simp [candidates,PartialPairing]
  let counts := candidates.image Finset.card
  have hcounts : counts.Nonempty := ⟨0,mem_image.mpr ⟨∅,hEmpty,card_empty⟩⟩
  obtain ⟨E,hE,hEC⟩ := mem_image.mp (max'_mem counts hcounts)
  have hpart := (mem_filter.mp hE).2
  refine ⟨E,hpart.1,hpart.2,?_⟩
  intro r hr s hs hL hR
  by_contra hn
  have hnr (p : Rect×Rect) (hp : p∈E) : r≠p.1 ∧ r≠p.2 := by
    constructor
    · intro he
      exact hn (Or.inl ⟨p,hp,Or.inl he⟩)
    · intro he
      exact hn (Or.inl ⟨p,hp,Or.inr he⟩)
  have hns (p : Rect×Rect) (hp : p∈E) : s≠p.1 ∧ s≠p.2 := by
    constructor
    · intro he
      exact hn (Or.inr ⟨p,hp,Or.inl he⟩)
    · intro he
      exact hn (Or.inr ⟨p,hp,Or.inr he⟩)
  have hnot : (r,s)∉E := fun hp => (hnr (r,s) hp).1 rfl
  have hsub : insert (r,s) E⊆legal := by
    intro p hp
    rcases mem_insert.mp hp with h|h
    · subst p
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,hL,hR⟩
    · exact mem_powerset.mp (mem_filter.mp hE).1 h
  have hpart' : PartialPairing F (insert (r,s) E) := by
    constructor
    · intro p hp
      rcases mem_insert.mp hp with h|h
      · subst p
        exact ⟨hr,hs,hL,hR⟩
      · exact hpart.1 p h
    · intro p hp q hq hne
      rcases mem_insert.mp hp with h|h <;> rcases mem_insert.mp hq with h'|h'
      · exact (hne (h.trans h'.symm)).elim
      · subst p
        exact ⟨(hnr q h').1,(hnr q h').2,(hns q h').1,(hns q h').2⟩
      · subst q
        exact ⟨(hnr p h).1.symm,(hns p h).1.symm,(hnr p h).2.symm,(hns p h).2.symm⟩
      · exact hpart.2 p h q h' hne
  have hE' : insert (r,s) E∈candidates := mem_filter.mpr ⟨mem_powerset.mpr hsub,hpart'⟩
  have hm : (insert (r,s) E).card ≤ counts.max' hcounts := le_max' counts _ (mem_image.mpr ⟨insert (r,s) E,hE',rfl⟩)
  rw [card_insert_of_notMem hnot,←hEC] at hm
  omega

theorem terminal_matching_at_most_one {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (F : Finset Rect) (E : Finset (Rect×Rect))
    (hN : 0 < N) (hPool : (pool S k (phaseLength N t)).card≤15)
    (hF : ∀ r∈F, r.Realized S N k t) (hTerm : Terminal F) (hPair : Pairing F E) :
    E=∅ ∧ F.card≤1 := by
  classical
  have hEmpty : E=∅ := by
    by_contra h
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨hp1,hp2,hL,hR⟩ := hPair.1 p hp
    have hh := one_shot_pair_charge hN (hF p.1 hp1) (hF p.2 hp2) hL hR
    omega
  refine ⟨hEmpty,card_le_one.mpr ?_⟩
  intro r hr s hs
  by_contra he
  have h := hTerm r hr s hs he
  have hMax := hPair.2.2 r hr s hs h.1 h.2
  rw [hEmpty] at hMax
  simp at hMax

theorem actual_rectangle_cluster_closure {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hN : 0 < N) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hPool : M.card≤15) (F : Finset Rect) (hF : ∀ r∈F, r.Realized S N k t) :
    (∃ A : Finset ℤ, (∀ r∈F, r.low=A) ∧
      ∀ a∈A, ∀ b∈F.biUnion Rect.high, ∃ d : ℕ, DoubleRow S N d k t a b) ∨
    (∃ B : Finset ℤ, (∀ r∈F, r.high=B) ∧
      ∀ b∈B, ∀ a∈F.biUnion Rect.low, ∃ d : ℕ, DoubleRow S N d k t a b) := by
  apply rectangle_cluster_closure F hN _ hF
  rw [←actual_pool_card hx hphase marks]
  exact hPool

/-- Exact phase-two controls: the sharp sixteen-mark domino supplies two
terminal blocks, so the empty pairing fails maximality. A fifteen-mark
K2,3 control supplies two rectangles with a common entire side, which must
be merged rather than charged as a terminal pair. -/
def sharpRect1 : Rect := ⟨{79,67},{126,124}⟩
def sharpRect2 : Rect := ⟨{79,83},{126,132}⟩

theorem sharp_rect1 : sharpRect1.Realized sharpS 66 sharpK false := by
  refine ⟨by decide,by decide,?_⟩
  intro a ha b hb
  simp only [sharpRect1,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨47,sharp_rows 0⟩
  · exact ⟨45,sharp_rows 2⟩
  · exact ⟨59,sharp_rows 1⟩
  · exact ⟨57,sharp_rows 3⟩

theorem sharp_rect2 : sharpRect2.Realized sharpS 66 sharpK false := by
  refine ⟨by decide,by decide,?_⟩
  intro a ha b hb
  simp only [sharpRect2,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨47,sharp_rows 0⟩
  · exact ⟨53,sharp_rows 5⟩
  · exact ⟨43,sharp_rows 4⟩
  · exact ⟨49,sharp_rows 6⟩

theorem sharp_empty_not_maximal :
    ¬Pairing ({sharpRect1,sharpRect2}:Finset Rect) ∅ := by
  intro h
  have hL : sharpRect1.low≠sharpRect2.low := by decide +kernel
  have hR : sharpRect1.high≠sharpRect2.high := by decide +kernel
  have he := h.2.2 sharpRect1 (by simp) sharpRect2 (by simp) hL hR
  simp at he

def sameSideS : Finset ℕ := {31,37,43,28,34,40}
def sameSideK : ℤ := 21553232
def sameSideRect1 : Rect := ⟨{45,48},{76,82}⟩
def sameSideRect2 : Rect := ⟨{45,48},{82,88}⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem same_side_control :
    (pool sameSideS sameSideK (phaseLength 44 false)).card=15 ∧
    sameSideRect1.Realized sameSideS 44 sameSideK false ∧
    sameSideRect2.Realized sameSideS 44 sameSideK false ∧
    sameSideRect1.low=sameSideRect2.low ∧ sameSideRect1≠sameSideRect2 := by
  refine ⟨by decide +kernel,?_,?_,rfl,by decide +kernel⟩
  · refine ⟨by decide,by decide,?_⟩
    intro a ha b hb
    simp only [sameSideRect1,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨31,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨37,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨28,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨34,by unfold DoubleRow; decide +kernel⟩
  · refine ⟨by decide,by decide,?_⟩
    intro a ha b hb
    simp only [sameSideRect2,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨37,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨43,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨34,by unfold DoubleRow; decide +kernel⟩
    · exact ⟨40,by unfold DoubleRow; decide +kernel⟩

/-- Count two disjoint rays of the affine corner set from the two minima. -/
theorem corner_ledger {A B C : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : ∀ a∈A, ∀ b∈B, 2*a-b∈C) :
    A.card + B.card ≤ C.card + 1 := by
  let u := A.min' ha
  let v := B.min' hb
  have hu : u∈A := min'_mem A ha
  have hv : v∈B := min'_mem B hb
  let f := fun a : ℤ => 2*a-v
  let g := fun b : ℤ => 2*u-b
  have hf : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    omega
  have hg : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    omega
  have hd : Disjoint (A.image f) ((B.erase v).image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',he⟩ := mem_image.mp hy
    obtain ⟨hne,hb''⟩ := mem_erase.mp hb'
    have h1 : u ≤ a := min'_le A a ha'
    have h2 : v ≤ b := min'_le B b hb''
    dsimp [f,g] at he
    omega
  have hs : A.image f ∪ (B.erase v).image g ⊆ C := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,ha',rfl⟩ := mem_image.mp h
      exact hc a ha' v hv
    · obtain ⟨b,hb',rfl⟩ := mem_image.mp h
      exact hc u hu b (mem_erase.mp hb').2
  have h := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ hf,
    card_image_of_injective _ hg, card_erase_of_mem hv] at h
  omega

/-- A complete middle block pays for its centers and both outer regions. -/
theorem biclique_ledger {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hN : 0 < N) (ha : A.Nonempty) (hb : B.Nonempty)
    (rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b) :
    3*(A.card+B.card) ≤ (pool S k (phaseLength N t)).card + 2 := by
  have hl := corner_ledger (C:=leftPool S N k (phaseLength N t)) ha hb (by
    intro a h b h'
    obtain ⟨d,hd⟩ := rows a h b h'
    exact (double_corner hd).1)
  have hr := corner_ledger (C:=rightPool S N k (phaseLength N t)) hb ha (by
    intro b h a h'
    obtain ⟨d,hd⟩ := rows a h' b h
    exact (double_corner hd).2)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro a h h'
    obtain ⟨d,hd⟩ := rows a h a h'
    obtain ⟨h₁,h₂⟩ := double_straddle hd
    omega
  have hs : A ∪ B ⊆ middlePool S N k (phaseLength N t) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨b,hb'⟩ := hb
      obtain ⟨d,hd'⟩ := rows x h b hb'
      exact hd'.2.2.2.1
    · obtain ⟨a,ha'⟩ := ha
      obtain ⟨d,hd'⟩ := rows a ha' x h
      exact hd'.2.2.2.2.1
  have hm := card_le_card hs
  rw [card_union_of_disjoint hd] at hm
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  omega

/-- At most five centers survive across the entire family of rectangles. -/
theorem cluster_center_cap {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (F : Finset Rect) (hN : 0 < N) (hPool : (pool S k (phaseLength N t)).card≤15)
    (hF : ∀ r∈F, r.Realized S N k t) :
    (F.biUnion Rect.low).card + (F.biUnion Rect.high).card ≤ 5 := by
  by_cases he : F.Nonempty
  · obtain ⟨r,hr⟩ := he
    have hlu : (F.biUnion Rect.low).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < r.low.card by rw [(hF r hr).1]; decide)
      exact ⟨x,mem_biUnion.mpr ⟨r,hr,hx⟩⟩
    have hhu : (F.biUnion Rect.high).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < r.high.card by rw [(hF r hr).2.1]; decide)
      exact ⟨x,mem_biUnion.mpr ⟨r,hr,hx⟩⟩
    have h := biclique_ledger (S:=S) (k:=k) (t:=t) hN hlu hhu (by
      intro a ha b hb
      rcases rectangle_cluster_closure F hN hPool hF with ⟨A,hA,h⟩|⟨B,hB,h⟩
      · obtain ⟨s,hs,ha'⟩ := mem_biUnion.mp ha
        exact h a (by rw [←hA s hs]; exact ha') b hb
      · obtain ⟨s,hs,hb'⟩ := mem_biUnion.mp hb
        exact h b (by rw [←hB s hs]; exact hb') a ha)
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Two translates of an ordered triple. Four places force an arithmetic
progression of the translation step. Five force at least one matching gap. -/
theorem triple_translate {C : Finset ℤ} {x y z d : ℤ}
    (hxy : x<y) (hyz : y<z) (hd : 0<d)
    (hx : x∈C) (hy : y∈C) (hz : z∈C)
    (hu : x+d∈C) (hv : y+d∈C) (hw : z+d∈C) :
    4 ≤ C.card ∧ (C.card ≤ 4 → y-x=d ∧ z-y=d) ∧
      (C.card ≤ 5 → y-x=d ∨ z-y=d ∨ z-x=d) := by
  let D : Finset ℤ := {x,y,z,z+d}
  have hD : D.card=4 := by
    simp [D,card_insert_of_notMem,show x≠y by omega,show x≠z by omega,
      show x≠z+d by omega,show y≠z by omega,show y≠z+d by omega,show z≠z+d by omega]
  have hs : D⊆C := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with h|h|h|h <;> rw [h] <;> assumption
  refine ⟨by have := card_le_card hs; omega,?_,?_⟩
  · intro hc
    have he : D=C := eq_of_subset_of_card_le hs (by omega)
    rw [←he] at hu hv
    simp only [D,mem_insert,mem_singleton] at hu hv
    omega
  · intro hc
    by_contra! h
    have hn : x+d∉D := by
      simp only [D,mem_insert,mem_singleton]
      omega
    have hm : y+d∉insert (x+d) D := by
      simp only [D,mem_insert,mem_singleton]
      omega
    have hh := card_le_card (show insert (y+d) (insert (x+d) D) ⊆ C from
      by
        intro w hw
        rcases mem_insert.mp hw with hw|hw
        · rw [hw]; exact hv
        rcases mem_insert.mp hw with hw|hw
        · rw [hw]; exact hu
        exact hs hw)
    rw [card_insert_of_notMem hm,card_insert_of_notMem hn,hD] at hh
    omega

/-- Simultaneous collisions in the two outer zones have incompatible scales. -/
theorem six_rows_outer {L R : Finset ℤ} {a b x y z : ℤ}
    (hab : a<b) (hxy : x<y) (hyz : y<z)
    (h : ∀ i∈({a,b}:Finset ℤ), ∀ j∈({x,y,z}:Finset ℤ),
      2*i-j∈L ∧ 2*j-i∈R) :
    10 ≤ L.card + R.card := by
  have ax := h a (by simp) x (by simp)
  have ay := h a (by simp) y (by simp)
  have az := h a (by simp) z (by simp)
  have bx := h b (by simp) x (by simp)
  have by' := h b (by simp) y (by simp)
  have bz := h b (by simp) z (by simp)
  have hl := triple_translate (d:=2*(b-a)) (by omega) (by omega) (by omega)
    az.1 ay.1 ax.1 (by rw [show 2*a-z+2*(b-a)=2*b-z by omega]; exact bz.1)
    (by rw [show 2*a-y+2*(b-a)=2*b-y by omega]; exact by'.1) (by rw [show 2*a-x+2*(b-a)=2*b-x by omega]; exact bx.1)
  have hr := triple_translate (d:=b-a) (by omega) (by omega) (by omega)
    bx.2 by'.2 bz.2 (by rw [show 2*x-b+(b-a)=2*x-a by omega]; exact ax.2)
    (by rw [show 2*y-b+(b-a)=2*y-a by omega]; exact ay.2) (by rw [show 2*z-b+(b-a)=2*z-a by omega]; exact az.2)
  by_cases hL : L.card ≤ 4
  · obtain ⟨h1,h2⟩ := hl.2.1 hL
    by_cases hR : R.card ≤ 5
    · have := hr.2.2 hR
      omega
    · omega
  by_cases hR : R.card ≤ 4
  · obtain ⟨h1,h2⟩ := hr.2.1 hR
    by_cases hL' : L.card ≤ 5
    · have := hl.2.2 hL'
      omega
    · omega
  omega

theorem outer_two_three {A B L R : Finset ℤ} (ha : A.card=2) (hb : B.card=3)
    (h : ∀ i∈A, ∀ j∈B, 2*i-j∈L ∧ 2*j-i∈R) :
    10 ≤ L.card + R.card := by
  obtain ⟨a,b,hab,he⟩ := pair_sorted ha
  let e := B.orderEmbOfFin hb
  apply six_rows_outer hab (e.strictMono (by decide : (0:Fin 3)<1))
    (e.strictMono (by decide : (1:Fin 3)<2))
  intro i hi j hj
  apply h i (by rw [he]; exact hi) j
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with h'|h'|h' <;> rw [h'] <;> exact B.orderEmbOfFin_mem hb _

/-- Either orientation forces fifteen marks. Equality leaves no spare middle mark. -/
theorem two_three_rigidity {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hN : 0<N)
    (size : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2))
    (rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b) :
    15 ≤ (pool S k (phaseLength N t)).card ∧
    ((pool S k (phaseLength N t)).card ≤ 15 →
      middlePool S N k (phaseLength N t) = A ∪ B) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hB : B.Nonempty := card_pos.mp (by omega)
  have ho : 10 ≤ (leftPool S N k (phaseLength N t)).card +
      (rightPool S N k (phaseLength N t)).card := by
    rcases size with ⟨ha,hb⟩|⟨ha,hb⟩
    · apply outer_two_three ha hb
      intro a ha' b hb'
      obtain ⟨d,hd⟩ := rows a ha' b hb'
      exact double_corner hd
    · rw [add_comm]
      apply outer_two_three hb ha
      intro b hb' a ha'
      obtain ⟨d,hd⟩ := rows a ha' b hb'
      exact (double_corner hd).symm
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro a h h'
    obtain ⟨d,hd⟩ := rows a h a h'
    obtain ⟨h₁,h₂⟩ := double_straddle hd
    omega
  have hs : A ∪ B ⊆ middlePool S N k (phaseLength N t) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨b,hb'⟩ := hB
      obtain ⟨d,hd'⟩ := rows x h b hb'
      exact hd'.2.2.2.1
    · obtain ⟨a,ha'⟩ := hA
      obtain ⟨d,hd'⟩ := rows a ha' x h
      exact hd'.2.2.2.2.1
  have hm := card_le_card hs
  have hu := card_union_of_disjoint hd
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  refine ⟨by omega, fun _ => (eq_of_subset_of_card_le hs (by omega)).symm⟩

theorem actual_two_three_ge15 {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hx : 1 ≤ x) (hN : 0 < N) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (size : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2))
    (rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b) :
    15 ≤ M.card := by
  rw [actual_pool_card hx hphase marks]
  exact (two_three_rigidity hN size rows).1

/-- The complete six-row block is realized at the lower bound. -/
theorem two_three_attained :
    (pool sameSideS sameSideK (phaseLength 44 false)).card=15 ∧
    ∀ a∈({45,48}:Finset ℤ), ∀ b∈({76,82,88}:Finset ℤ),
      ∃ d : ℕ, DoubleRow sameSideS 44 d sameSideK false a b := by
  refine ⟨same_side_control.1,?_⟩
  intro a ha b hb
  have h : b∈sameSideRect1.high ∨ b∈sameSideRect2.high := by
    simp only [sameSideRect1,sameSideRect2,mem_insert,mem_singleton] at hb ⊢
    tauto
  rcases h with h|h
  · exact same_side_control.2.1.2.2 a ha b h
  · exact same_side_control.2.2.1.2.2 a ha b h

/-- Saturation bounds all double labels, including rows outside the supplied block. -/
theorem two_three_all_doubles {S D : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hN : 0<N)
    (size : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2))
    (rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b)
    (budget : (pool S k (phaseLength N t)).card ≤ 15)
    (hD : ∀ d∈D, ∃ a b, DoubleRow S N d k t a b) :
    D.card ≤ 6 := by
  have he := (two_three_rigidity hN size rows).2 budget
  let f := fun p : ℤ × ℤ => (p.2-p.1).toNat
  have hs : D ⊆ (A ×ˢ B).image f := by
    intro d hd
    obtain ⟨a,b,h⟩ := hD d hd
    obtain ⟨hl,hr⟩ := double_straddle h
    have ha := h.2.2.2.1
    have hb := h.2.2.2.2.1
    rw [he] at ha hb
    have ha' : a∈A := by
      rcases mem_union.mp ha with h'|h'
      · exact h'
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
      obtain ⟨e,he'⟩ := rows i hi a h'
      have := (double_straddle he').2
      omega
    have hb' : b∈B := by
      rcases mem_union.mp hb with h'|h'
      · obtain ⟨j,hj⟩ := card_pos.mp (show 0<B.card by omega)
        obtain ⟨e,he'⟩ := rows b h' j hj
        have := (double_straddle he').1
        omega
      exact h'
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha',hb'⟩,?_⟩
    have hg := h.2.2.2.2.2.2.2.1
    change (b-a).toNat = d
    omega
  have hc := (card_le_card hs).trans card_image_le
  rw [card_product] at hc
  rcases size with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at hc <;> exact hc

/-- Possible full steps with the first middle hit at i, oriented toward the
outer zone by key. Every own corner is strictly behind the required mark. -/
noncomputable def escapes (A B C : Finset ℤ) (key : ℤ → ℤ) : Finset ℕ :=
  A.biUnion fun i => (C.filter fun z => ∀ j∈B, key z < key (2*i-j)).image
    fun z => (i-z).natAbs

/-- Peeling an extreme center. Only centers further out can supply a mark.
The innermost center also loses at least its entire own row of corners. -/
theorem escape_count {A B C : Finset ℤ} (key : ℤ → ℤ)
    (mono : ∀ i j b : ℤ, key (2*i-b) < key (2*j-b) → key i < key j)
    (gen : ∀ z∈C, ∃ i∈A, ∃ b∈B, z=2*i-b)
    (own : ∀ i∈A, ∀ b∈B, 2*i-b∈C)
    (sz : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2)) :
    (escapes A B C key).card + (if A.card=2 then 3 else 0) ≤ C.card := by
  classical
  let T := fun i : ℤ => C.filter fun z => ∀ j∈B, key z < key (2*i-j)
  let U := fun i : ℤ => (T i).image fun z => (i-z).natAbs
  have cap (i : ℤ) (hi : i∈A) : (U i).card + B.card ≤ C.card := by
    let f := fun b : ℤ => 2*i-b
    have hf : Function.Injective f := by
      intro a b h
      change 2*i-a=2*i-b at h
      omega
    have hd : Disjoint (T i) (B.image f) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz'
      exact lt_irrefl _ ((mem_filter.mp hz).2 b hb)
    have hs : T i ∪ B.image f ⊆ C := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact (mem_filter.mp h).1
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact own i hi b hb
    have h := card_le_card hs
    rw [card_union_of_disjoint hd,card_image_of_injective _ hf] at h
    have hh : (U i).card ≤ (T i).card := card_image_le
    omega
  have peel (i : ℤ) :
      (U i).card ≤ (A.filter fun j => key j < key i).card * B.card := by
    let P := A.filter fun j => key j < key i
    have hs : T i ⊆ (P ×ˢ B).image (fun p => 2*p.1-p.2) := by
      intro z hz
      obtain ⟨hz',h⟩ := mem_filter.mp hz
      obtain ⟨j,hj,b,hb,rfl⟩ := gen z hz'
      exact mem_image.mpr ⟨(j,b),mem_product.mpr
        ⟨mem_filter.mpr ⟨hj,mono j i b (h b hb)⟩,hb⟩,rfl⟩
    have hh := (card_le_card hs).trans card_image_le
    rw [card_product] at hh
    exact le_trans card_image_le hh
  obtain ⟨u,hu,hmin⟩ := exists_min_image A key (card_pos.mp (by omega))
  have hz : U u = ∅ := by
    have ht : (A.filter fun j => key j < key u) = ∅ := by
      ext z
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => (not_lt_of_ge (hmin z h.1)) h.2
    have h := peel u
    rw [ht,card_empty,zero_mul] at h
    exact card_eq_zero.mp (by omega)
  have hc := card_erase_of_mem hu
  have he : escapes A B C key = (A.erase u).biUnion U := by
    change A.biUnion U = _
    conv => lhs; rw [←insert_erase hu,biUnion_insert,hz,empty_union]
  rw [he]
  rcases sz with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show (A.erase u).card=1 by omega)
    have hv' : v∈A := (mem_erase.mp (show v∈A.erase u by rw [hv]; simp)).2
    rw [hv, singleton_biUnion,if_pos ha,←hb]
    exact cap v hv'
  · obtain ⟨v,hv,hvmin⟩ := exists_min_image (A.erase u) key (card_pos.mp (by omega))
    have ht : (A.filter fun j => key j < key v) ⊆ {u} := by
      intro j hj
      obtain ⟨hj',hlt⟩ := mem_filter.mp hj
      apply mem_singleton.mpr
      by_contra hn
      exact (not_lt_of_ge (hvmin j (mem_erase.mpr ⟨hn,hj'⟩))) hlt
    have hp := peel v
    have ht' := card_le_card ht
    rw [card_singleton] at ht'
    rw [hb] at hp
    have hwc := card_erase_of_mem hv
    obtain ⟨w,hw⟩ := card_eq_one.mp (show ((A.erase u).erase v).card=1 by omega)
    have hw' : w∈A := (mem_erase.mp (mem_erase.mp
      (show w∈(A.erase u).erase v by rw [hw]; simp)).2).2
    have hwcap := cap w hw'
    rw [←insert_erase hv,hw,biUnion_insert,singleton_biUnion,if_neg (by omega)]
    have := card_union_le (U v) (U w)
    omega

/-- Every step has a consecutive pair straddling the midpoint. If the pair
leaves the middle band, its third hit lies beyond every own corner. -/
theorem midpoint_cover {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hSteps : ∀ d∈S, 0<d ∧ d≤N)
    (hm : middlePool S N k (phaseLength N t) = A ∪ B)
    (lo : ∀ a∈A, (N:ℤ)<a ∧ 2*a≤3*(N:ℤ))
    (hi : ∀ b∈B, 3*(N:ℤ)<2*b ∧ b≤2*(N:ℤ)) :
    S ⊆ (((A ×ˢ B).image fun p => (p.2-p.1).toNat) ∪
      escapes A B (leftPool S N k (phaseLength N t)) id) ∪
      escapes B A (rightPool S N k (phaseLength N t)) Neg.neg ∪ {N} := by
  intro d hd
  obtain ⟨dp,du⟩ := hSteps d hd
  by_cases he : d=N
  · exact mem_union.mpr (Or.inr (mem_singleton.mpr he))
  apply mem_union.mpr
  left
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dl : (d:ℤ)<N := by omega
  let c := 3*(N:ℤ)/2
  let p := c-(k+c)%(d:ℤ)
  let q := p+(d:ℤ)
  have hc : 2*c≤3*(N:ℤ) ∧ 3*(N:ℤ)<2*c+2 := by dsimp [c]; omega
  have hp : p≤c ∧ c<q := by
    have h1 := Int.emod_nonneg (k+c) dn.ne'
    have h2 := Int.emod_lt_of_pos (k+c) dn
    dsimp [q,p]
    omega
  have hq : q=p+(d:ℤ) := rfl
  have hL := phaseLength_ge N t
  have hpr : p∈row d k (phaseLength N t) := by
    refine mem_row.mpr ⟨by omega,by omega,?_⟩
    refine ⟨(k+c)/(d:ℤ),?_⟩
    have := Int.emod_add_mul_ediv (k+c) (d:ℤ)
    dsimp [p]
    omega
  have hqr : q∈row d k (phaseLength N t) := row_next hpr (by omega) (by omega)
  have pa (h : (N:ℤ)<p) : p∈A := by
    have hh : p∈middlePool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨row_mem_pool hd hpr,h,by omega⟩
    rw [hm] at hh
    rcases mem_union.mp hh with h'|h'
    · exact h'
    have := hi p h'
    omega
  have qb (h : q≤2*(N:ℤ)) : q∈B := by
    have hh : q∈middlePool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨row_mem_pool hd hqr,by omega,h⟩
    rw [hm] at hh
    rcases mem_union.mp hh with h'|h'
    · have := lo q h'
      omega
    exact h'
  by_cases h : (N:ℤ)<p
  · apply mem_union.mpr
    left
    by_cases h' : q≤2*(N:ℤ)
    · exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨(p,q),mem_product.mpr ⟨pa h,qb h'⟩,by change (q-p).toNat=d; omega⟩))
    apply mem_union.mpr
    right
    have hr := row_prev hpr (by omega) (by omega)
    refine mem_biUnion.mpr ⟨p,pa h,mem_image.mpr ⟨p-(d:ℤ),mem_filter.mpr
      ⟨mem_filter.mpr ⟨row_mem_pool hd hr,by omega⟩,?_⟩,?_⟩⟩
    · intro j hj
      have := hi j hj
      change p-(d:ℤ)<2*p-j
      omega
    · change (p-(p-(d:ℤ))).natAbs=d
      omega
  apply mem_union.mpr
  right
  have hr := row_next hqr (by omega) (by omega)
  refine mem_biUnion.mpr ⟨q,qb (by omega),mem_image.mpr ⟨q+(d:ℤ),mem_filter.mpr
    ⟨mem_filter.mpr ⟨row_mem_pool hd hr,by omega⟩,?_⟩,?_⟩⟩
  · intro j hj
    have := lo j hj
    change -(q+(d:ℤ)) < -(2*q-j)
    omega
  · change (q-(q+(d:ℤ))).natAbs=d
    omega

/-- A saturated two-by-three block rules out deficiency outright, even
with arbitrary additional labels and unrestricted row lengths. -/
theorem two_three_no_deficit {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    {A B : Finset ℤ} (hN : 0<N) (hSteps : ∀ d∈S, 0<d ∧ d≤N)
    (size : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2))
    (rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b)
    (budget : (pool S k (phaseLength N t)).card ≤ 15) : S.card ≤ 14 := by
  let L := leftPool S N k (phaseLength N t)
  let R := rightPool S N k (phaseLength N t)
  let C := (A ×ˢ B).image fun p => 2*p.1-p.2
  let E := (B ×ˢ A).image fun p => 2*p.1-p.2
  have hm := (two_three_rigidity hN size rows).2 budget
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hB : B.Nonempty := card_pos.mp (by omega)
  have lo (a : ℤ) (ha : a∈A) : (N:ℤ)<a ∧ 2*a≤3*(N:ℤ) := by
    obtain ⟨b,hb⟩ := hB
    obtain ⟨d,hd⟩ := rows a ha b hb
    exact ⟨(mem_filter.mp hd.2.2.2.1).2.1,(double_straddle hd).1⟩
  have hi (b : ℤ) (hb : b∈B) : 3*(N:ℤ)<2*b ∧ b≤2*(N:ℤ) := by
    obtain ⟨a,ha⟩ := hA
    obtain ⟨d,hd⟩ := rows a ha b hb
    exact ⟨(double_straddle hd).2,(mem_filter.mp hd.2.2.2.2.1).2.2⟩
  have hdis : Disjoint A B := disjoint_left.mpr (by
    intro i h h'
    have hlower := lo i h
    have hupper := hi i h'
    omega)
  have sum : L.card + R.card ≤ 10 := by
    have h := split_pool_card (S:=S) (k:=k) (L:=phaseLength N t) hN
    rw [hm,card_union_of_disjoint hdis] at h
    dsimp only [L,R]
    omega
  have corners (a : ℤ) (ha : a∈A) (b : ℤ) (hb : b∈B) :
      2*a-b∈C ∧ 2*b-a∈E :=
    ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,
     mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩⟩
  have outer : 10 ≤ C.card+E.card := by
    rcases size with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact outer_two_three ha hb corners
    rw [add_comm]
    exact outer_two_three hb ha (fun b h a h' => (corners a h' b h).symm)
  have cl : C⊆L := by
    intro z hz
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨d,hd⟩ := rows a ha b hb
    exact (double_corner hd).1
  have er : E⊆R := by
    intro z hz
    obtain ⟨⟨b,a⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,ha⟩ := mem_product.mp hp
    obtain ⟨d,hd⟩ := rows a ha b hb
    exact (double_corner hd).2
  have hl := card_le_card cl
  have hr := card_le_card er
  have ce := eq_of_subset_of_card_le cl (by omega)
  have ee := eq_of_subset_of_card_le er (by omega)
  have left := escape_count (A:=A) (B:=B) (C:=L) id
    (by intro i j b h; change 2*i-b<2*j-b at h; change i<j; omega)
    (by
      intro z hz
      rw [←ce] at hz
      obtain ⟨⟨i,b⟩,hp,rfl⟩ := mem_image.mp hz
      exact ⟨i,(mem_product.mp hp).1,b,(mem_product.mp hp).2,rfl⟩)
    (fun i h b h' => cl (corners i h b h').1) size
  have right := escape_count (A:=B) (B:=A) (C:=R) Neg.neg
    (by intro i j b h; change -(2*i-b)< -(2*j-b) at h; change -i< -j; omega)
    (by
      intro z hz
      rw [←ee] at hz
      obtain ⟨⟨i,b⟩,hp,rfl⟩ := mem_image.mp hz
      exact ⟨i,(mem_product.mp hp).1,b,(mem_product.mp hp).2,rfl⟩)
    (fun i h b h' => er (corners b h' i h).2) (by omega)
  let P := (A ×ˢ B).image fun p => (p.2-p.1).toNat
  let X := escapes A B L id
  let Y := escapes B A R Neg.neg
  have hp : P.card ≤ 6 := by
    apply le_trans card_image_le
    rw [card_product]
    rcases size with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> decide
  have hs : S.card ≤ (((P∪X)∪Y)∪{N}).card := card_le_card (midpoint_cover hSteps hm lo hi)
  have h1 := card_union_le P X
  have h2 := card_union_le (P∪X) Y
  have h3 := card_union_le ((P∪X)∪Y) {N}
  rw [card_singleton] at h3
  change X.card + _ ≤ L.card at left
  change Y.card + _ ≤ R.card at right
  split_ifs at left right <;> omega

/-- Any deficient window through sixteen labels supports at most one
distinct realized rectangle, with no restriction on the other rows. -/
theorem deficient_rectangle_unique {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (hSteps : ∀ d∈S, 0<d ∧ d≤N) (h16 : S.card≤16)
    (bad : (pool S k (phaseLength N t)).card < S.card)
    (F : Finset Rect) (hF : ∀ r∈F, r.Realized S N k t) : F.card ≤ 1 := by
  have budget : (pool S k (phaseLength N t)).card ≤ 15 := by omega
  have cap := cluster_center_cap F hN budget hF
  let A := F.biUnion Rect.low
  let B := F.biUnion Rect.high
  have rows : ∀ a∈A, ∀ b∈B, ∃ d : ℕ, DoubleRow S N d k t a b := by
    intro a ha b hb
    rcases rectangle_cluster_closure F hN budget hF with ⟨U,hU,h⟩|⟨V,hV,h⟩
    · obtain ⟨r,hr,ha'⟩ := mem_biUnion.mp ha
      exact h a (by rw [←hU r hr]; exact ha') b hb
    · obtain ⟨r,hr,hb'⟩ := mem_biUnion.mp hb
      exact h b (by rw [←hV r hr]; exact hb') a ha
  have sub (r : Rect) (hr : r∈F) : r.low⊆A ∧ r.high⊆B :=
    ⟨fun _ h => mem_biUnion.mpr ⟨r,hr,h⟩,fun _ h => mem_biUnion.mpr ⟨r,hr,h⟩⟩
  apply card_le_one.mpr
  intro r hr s hs
  have ra := (hF r hr).1
  have rb := (hF r hr).2.1
  have sa := (hF s hs).1
  have sb := (hF s hs).2.1
  have ha := card_le_card (sub r hr).1
  have hb := card_le_card (sub r hr).2
  change A.card+B.card≤5 at cap
  by_cases h : A.card=2 ∧ B.card=2
  · have hl := (eq_of_subset_of_card_le (sub r hr).1 (by omega)).trans
      (eq_of_subset_of_card_le (sub s hs).1 (by omega)).symm
    have hh := (eq_of_subset_of_card_le (sub r hr).2 (by omega)).trans
      (eq_of_subset_of_card_le (sub s hs).2 (by omega)).symm
    cases r
    cases s
    exact congrArg₂ Rect.mk hl hh
  have sz : (A.card=2 ∧ B.card=3) ∨ (A.card=3 ∧ B.card=2) := by omega
  have h15 := (two_three_rigidity hN sz rows).1
  have h14 := two_three_no_deficit hN hSteps sz rows budget
  omega

theorem actual_deficient_rectangle_unique {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1≤x) (hN : 0<N) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hSteps : ∀ d∈S, 0<d ∧ d≤N) (h16 : S.card≤16) (bad : M.card<S.card)
    (F : Finset Rect) (hF : ∀ r∈F, r.Realized S N k t) : F.card ≤ 1 := by
  rw [actual_pool_card hx hphase marks] at bad
  exact deficient_rectangle_unique hN hSteps h16 bad F hF

#print axioms escape_count
#print axioms midpoint_cover
#print axioms two_three_no_deficit
#print axioms deficient_rectangle_unique
#print axioms actual_deficient_rectangle_unique
#print axioms triple_translate
#print axioms six_rows_outer
#print axioms outer_two_three
#print axioms two_three_rigidity
#print axioms actual_two_three_ge15
#print axioms two_three_attained
#print axioms two_three_all_doubles
#print axioms corner_ledger
#print axioms biclique_ledger
#print axioms cluster_center_cap
#print axioms sharp_rect1
#print axioms sharp_rect2
#print axioms sharp_empty_not_maximal
#print axioms same_side_control
#print axioms positive_shift_pair
#print axioms four_shift_false
#print axioms shared_vertex_outer_ge9
#print axioms rect_outer_ge7
#print axioms same_corners_share_low
#print axioms disjoint_rectangles_ge16
#print axioms shared_vertex_pair_charge
#print axioms shared_low_ge16
#print axioms shared_high_ge16
#print axioms shared_edge_ge16
#print axioms one_shot_pair_charge
#print axioms rectangle_cluster_closure
#print axioms one_shot_pairing_exists
#print axioms terminal_matching_at_most_one
#print axioms actual_rectangle_cluster_closure
end Tyler650.Domino
