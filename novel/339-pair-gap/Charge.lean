module

public import Pairs
public import Cycles

@[expose] public section

namespace MatchingGap.Charge
open Finset Frame
open scoped Classical
attribute [local instance] MatchingGap.Frame.perms

variable {X : Type} [DecidableEq X] [Fintype X]

/-- Oriented complementary pairs. A is a core and R is the pool of pivots. -/
noncomputable def pivots (P : Finset X → Prop) (a R : Finset X) :=
  R.filter (fun i => P (insert i a) ∧ P (R.erase i))

omit [Fintype X] in
private theorem swap_sets {a R : Finset X} {p w : X}
    (hp : p ∈ R) (hw : w ∈ R) (dis : Disjoint a R) :
    a.map (Equiv.swap p w).toEmbedding = a ∧ R.map (Equiv.swap p w).toEmbedding = R := by
  constructor
  · refine eq_of_subset_of_card_le ?_ (by rw [card_map])
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    change Equiv.swap p w i ∈ a
    rwa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi (disjoint_right.mp dis hp))
      (ne_of_mem_of_not_mem hi (disjoint_right.mp dis hw))]
  · refine eq_of_subset_of_card_le ?_ (by rw [card_map])
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    change Equiv.swap p w i ∈ R
    by_cases ip : i = p
    · simpa [ip] using hw
    by_cases iw : i = w
    · simpa [iw] using hp
    rwa [Equiv.swap_apply_of_ne_of_ne ip iw]

private noncomputable def hit (P : Finset X → Prop) (a R : Finset X) (w : X)
    (σ : Equiv.Perm X) :=
  flag (P (insert (σ w) (a.map σ.toEmbedding)) ∧ P ((R.map σ.toEmbedding).erase (σ w)))

private theorem swap_sum (P : Finset X → Prop) {a R : Finset X} {p w : X}
    (hp : p ∈ R) (hw : w ∈ R) (dis : Disjoint a R) :
    (∑ σ, hit P a R p σ) = ∑ σ, hit P a R w σ := by
  let τ := Equiv.swap p w
  let e := Equiv.equivCongr τ.symm (Equiv.refl X)
  obtain ⟨ha,hr⟩ := swap_sets hp hw dis
  rw [← e.sum_comp (hit P a R p)]
  apply sum_congr rfl
  intro σ _
  change hit P a R p (τ.trans σ) = _
  have changeMap (s : Finset X) :
      s.map (τ.trans σ).toEmbedding = (s.map τ.toEmbedding).map σ.toEmbedding := by
    rw [map_map]; rfl
  unfold hit
  rw [changeMap, changeMap, Equiv.trans_apply, show τ p = w by simp [τ], ha, hr]

private theorem pivot_sum (P : Finset X → Prop) {a R : Finset X} {p : X}
    (hp : p ∈ R) (dis : Disjoint a R) :
    R.card * (∑ σ, hit P a R p σ) =
      ∑ σ : Equiv.Perm X, (pivots P (a.map σ.toEmbedding) (R.map σ.toEmbedding)).card := by
  calc
    _ = ∑ _ ∈ R, ∑ σ, hit P a R p σ := by simp
    _ = ∑ w ∈ R, ∑ σ, hit P a R w σ := sum_congr rfl fun _ hw => swap_sum P hp hw dis
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      unfold pivots
      have e := sum_boole (R := ℕ) (fun i => P (insert i (a.map σ.toEmbedding)) ∧ P ((R.map σ.toEmbedding).erase i)) (R.map σ.toEmbedding)
      rw [sum_map, Nat.cast_id] at e
      refine Eq.trans ?_ e
      apply sum_congr rfl
      intro i _
      unfold hit flag
      simp only [Equiv.coe_toEmbedding]
      split_ifs <;> rfl

variable {k : ℕ}

def Light (P : Finset X → Prop) (G : Finset X → ℕ) (k : ℕ) : Prop :=
  ∀ a R d : Finset X, a.card = k+1 → R.card = k+3 → d.card = k →
    Disjoint a R → Disjoint a d → Disjoint R d →
    2*(2*k+5) * (pivots P a R).card ≤ (k+3)*(k+1)*G d

private noncomputable def pairSum (P : Finset X → Prop) (a b : Finset X) (p q : X) :=
  ∑ σ : Equiv.Perm X, flag (P ((insert p a).map σ.toEmbedding) ∧
    P ((insert q b).map σ.toEmbedding))

def Budget (P : Finset X → Prop) (G : Finset X → ℕ) (k : ℕ) : Prop :=
  Pairs.ordered P univ (k+2) ≤ (2*k+3).choose (k+2) *
    ∑ e ∈ (univ : Finset X).powersetCard k, G e

private theorem pay (size : Fintype.card X = 3*(k+1)+2)
    {P : Finset X → Prop} {G : Finset X → ℕ} (small : Light P G k ∨ Budget P G k)
    {a b c : Finset X} {p q : X} (h : Board (k+1) a b c p q) :
    2 * (Fintype.card X).choose (k+1) * pairSum P a b p q ≤
      Fintype.card (Equiv.Perm X) * ∑ e ∈ (univ : Finset X).powersetCard k, G e := by
  rcases small with small|total
  case inr =>
    have hp := h.pfree
    have hq := h.qfree
    simp only [mem_union,not_or] at hp hq
    have z := Pairs.uniform P (show Disjoint (insert p a) (insert q b) by
      simp [disjoint_insert_left,disjoint_insert_right,h.diff.symm,hp.1.2,hq.1.1,h.ab])
      ((card_insert_of_notMem hp.1.1).trans (congrArg Nat.succ h.ca))
      ((card_insert_of_notMem hq.1.2).trans (congrArg Nat.succ h.cb))
    have ratio : (Fintype.card X).choose (k+2) = 2 * (Fintype.card X).choose (k+1) := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+2)
      rw [Nat.choose_succ_right_eq, show Fintype.card X - (k+1) = 2*(k+2) by omega]
      ac_rfl
    rw [show (k+1).succ = k+2 by rfl,ratio,show Fintype.card X - (k+2) = 2*k+3 by omega] at z
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show k+2 ≤ 2*k+3 by omega))
    rw [Nat.mul_left_comm,show pairSum P a b p q = Pairs.mass P (insert p a) (insert q b) by rfl,
      z,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ total
  obtain ⟨d,dc,hd⟩ := exists_subset_card_eq (show k ≤ c.card by rw [h.cc]; omega)
  let R := insert p (insert q b)
  have hp := h.pfree
  have hq := h.qfree
  simp only [mem_union, not_or] at hp hq
  have hp' : p ∉ insert q b := by simp [h.diff,hp.1.2]
  have hr : R.card = k+3 := by rw [show R = _ from rfl, card_insert_of_notMem hp',
    card_insert_of_notMem hq.1.2, h.cb]
  have pa : p ∈ R := mem_insert_self _ _
  have ar : Disjoint a R := by simp [R, disjoint_insert_right, hp.1.1, hq.1.1, h.ab]
  have ad := disjoint_of_subset_right dc h.ac
  have rd : Disjoint R d := disjoint_of_subset_right dc (by
    simp [R, disjoint_insert_left, hp.2, hq.2,h.bc])
  have z := sum_le_sum (s := (univ : Finset (Equiv.Perm X))) fun σ _ =>
    small (a.map σ.toEmbedding) (R.map σ.toEmbedding) (d.map σ.toEmbedding)
      (by rw [card_map,h.ca]) (by rw [card_map,hr]) (by rw [card_map,hd])
      ((disjoint_map _).mpr ar) ((disjoint_map _).mpr ad) ((disjoint_map _).mpr rd)
  rw [← mul_sum, ← mul_sum, ← pivot_sum P pa ar, hr] at z
  have eq : (∑ σ, hit P a R p σ) = pairSum P a b p q := by
    apply sum_congr rfl
    intro σ _
    unfold hit
    rw [show σ p = σ.toEmbedding p from rfl, ← map_erase,
      show R.erase p = insert q b from erase_insert hp', map_insert _ p a]
  rw [eq] at z
  have z' : 2*(2*k+5)*pairSum P a b p q ≤ (k+1)*orbit G d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+3 by omega)
    rw [Nat.mul_left_comm (k+3), ← Nat.mul_assoc (k+3) (k+1)]
    exact z
  have ratio := Nat.choose_succ_right_eq (Fintype.card X) k
  rw [show Fintype.card X - k = 2*k+5 by omega] at ratio
  rw [← uniform G d hd]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k+5 by omega)
  calc
    _ = (Fintype.card X).choose (k+1) * (2*(2*k+5)*pairSum P a b p q) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ z'
    _ = _ := by rw [← Nat.mul_assoc, ratio]; ac_rfl

omit [Fintype X] in
private theorem rotate {a b c : Finset X} {p q : X} (h : Board k a b c p q) :
    Board k b c a p q := by
  obtain ⟨ha,hb,hc,ab,ac,bc,hp,hq,d⟩ := h
  simp only [mem_union, not_or] at hp hq
  exact ⟨hb,hc,ha,bc,ab.symm,ac.symm,by simp [hp],by simp [hq],d⟩

omit [Fintype X] in
private theorem flip {a b c : Finset X} {p q : X} (h : Board k a b c p q) :
    Board k b a c p q := by
  obtain ⟨ha,hb,hc,ab,ac,bc,hp,hq,d⟩ := h
  exact ⟨hb,ha,hc,ab.symm,bc,ac,by rwa [union_comm b a],by rwa [union_comm b a],d⟩

private theorem arithmetic (u v w x y z da db dc : ℕ)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : u + v > 0 → 2 ≤ db + dc)
    (hb : w + x > 0 → 2 ≤ da + dc)
    (hc : y + z > 0 → 2 ≤ da + db) :
    u+v+w+x+y+z ≤ da+db+dc + u*x + w*z + y*v + w*v + u*z + y*x := by
  have lower {i j : ℕ} (h : i ≤ 1) (h' : j ≤ 1) : i+j ≤ 1+i*j := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp; omega
  have := lower hu hx
  have := lower hw hz
  have := lower hy hv
  have := lower hw hv
  have := lower hu hz
  have := lower hy hx
  omega

private theorem and_flag (a b : Prop) : flag a * flag b = flag (a ∧ b) := by
  unfold flag
  split_ifs <;> first | decide | tauto

set_option maxHeartbeats 1600000 in
theorem average {P : Finset X → Prop} {D G : Finset X → ℕ}
    (size : Fintype.card X = 3*(k+1)+2)
    (cross : ∀ e b c, e.card = k+2 → b.card = k+1 → c.card = k+1 →
      Disjoint e b → Disjoint e c → Disjoint b c → P e → 2 ≤ D b + D c)
    (small : Light P G k ∨ Budget P G k) :
    (∑ e ∈ (univ : Finset X).powersetCard (k+2), flag (P e)) ≤
    (∑ e ∈ (univ : Finset X).powersetCard (k+1), D e) +
      ∑ e ∈ (univ : Finset X).powersetCard k, G e := by
  obtain ⟨a,b,c,p,q,h⟩ := board_exists size
  let α := fun s => flag (P s)
  have z : orbit α (insert p a) + orbit α (insert q a) + orbit α (insert p b) +
      orbit α (insert q b) + orbit α (insert p c) + orbit α (insert q c) ≤
      orbit D a + orbit D b + orbit D c + pairSum P a b p q + pairSum P b c p q +
        pairSum P c a p q + pairSum P b a p q + pairSum P a c p q + pairSum P c b p q := by
    unfold orbit pairSum
    simp_rw [← sum_add_distrib]
    apply sum_le_sum
    intro σ _
    have aux {u v w : Finset X} (j : Board (k+1) u v w p q) :
        α ((insert p u).map σ.toEmbedding) + α ((insert q u).map σ.toEmbedding) > 0 →
          2 ≤ D (v.map σ.toEmbedding) + D (w.map σ.toEmbedding) := by
      have one {i : X} (hi : i ∉ u ∪ v ∪ w) (ok : P ((insert i u).map σ.toEmbedding)) :
          2 ≤ D (v.map σ.toEmbedding) + D (w.map σ.toEmbedding) := by
        simp only [mem_union,not_or] at hi
        exact cross _ _ _ (by rw [card_map,card_insert_of_notMem hi.1.1,j.ca])
          (by rw [card_map,j.cb]) (by rw [card_map,j.cc])
          ((disjoint_map _).mpr (disjoint_insert_left.mpr ⟨hi.1.2,j.ab⟩))
          ((disjoint_map _).mpr (disjoint_insert_left.mpr ⟨hi.2,j.ac⟩)) ((disjoint_map _).mpr j.bc) ok
      intro lhs
      by_contra bad
      simp only [α,flag,ite_false,show ¬ P ((insert p u).map σ.toEmbedding) from fun e => bad (one j.pfree e),
        show ¬ P ((insert q u).map σ.toEmbedding) from fun e => bad (one j.qfree e)] at lhs
      omega
    have tmp := arithmetic _ _ _ _ _ _ _ _ _ (flag_le _) (flag_le _) (flag_le _) (flag_le _)
      (flag_le _) (flag_le _) (aux h) (fun v => (aux (rotate h) v).trans (Nat.add_comm _ _).le)
        (aux (rotate (rotate h)))
    simp only [and_flag] at tmp
    exact tmp
  have hp := h.pfree
  have hq := h.qfree
  simp only [mem_union,not_or] at hp hq
  have ratio : (Fintype.card X).choose (k+2) = 2 * (Fintype.card X).choose (k+1) := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+2)
    rw [Nat.choose_succ_right_eq, show Fintype.card X - (k+1) = 2*(k+2) by omega]
    ac_rfl
  have zz := Nat.mul_le_mul_left (2 * (Fintype.card X).choose (k+1)) z
  have un {e : Finset X} (he : e.card = k+2) := (congrArg (fun m => m * orbit α e) ratio.symm).trans
    (uniform α e he)
  simp only [Nat.mul_add, un ((card_insert_of_notMem hp.1.1).trans (congrArg Nat.succ h.ca)),
    un ((card_insert_of_notMem hp.1.2).trans (congrArg Nat.succ h.cb)),
    un ((card_insert_of_notMem hp.2).trans (congrArg Nat.succ h.cc)),
    un ((card_insert_of_notMem hq.1.1).trans (congrArg Nat.succ h.ca)),
    un ((card_insert_of_notMem hq.1.2).trans (congrArg Nat.succ h.cb)),
    un ((card_insert_of_notMem hq.2).trans (congrArg Nat.succ h.cc))] at zz
  rw [Nat.mul_assoc 2 _ (orbit D a), Nat.mul_assoc 2 _ (orbit D b), Nat.mul_assoc 2 _ (orbit D c),
    uniform D _ h.ca,uniform D _ h.cb,uniform D _ h.cc] at zz
  have := pay size small h
  have := pay size small (rotate h)
  have := pay size small (rotate (rotate h))
  have := pay size small (flip h)
  have := pay size small (flip (rotate h))
  have := pay size small (flip (rotate (rotate h)))
  let _ : Nonempty (Equiv.Perm X) := ⟨Equiv.refl X⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Equiv.Perm X))
  rw [Nat.mul_add]
  change Fintype.card (Equiv.Perm X) * (∑ e ∈ (univ : Finset X).powersetCard (k+2), α e) ≤ _
  omega

/-- Simultaneous pivot constraint, with r = k+2. -/
def Thin (F : Edge → Prop) (T : Edge) (k : ℕ) : Prop :=
  ∀ a R : Edge, a ⊆ T → R ⊆ T → a.card = k+1 → R.card = k+3 → Disjoint a R →
    2*(2*k+5) * (pivots F a R).card ≤ (k+3)*(k+1)

private theorem represented {F : Edge → Prop} {T : Edge} {x y : ℕ}
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2)) (thin : Thin F T k) :
    Light (fun s : Finset ↥T => F (s.map (Function.Embedding.subtype _)))
      (fun d => flag (¬ F (insert x (insert y (d.map (Function.Embedding.subtype _)))))) k := by
  let f : ↥T ↪ ℕ := Function.Embedding.subtype _
  have sub (s : Finset ↥T) : s.map f ⊆ T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact i.property
  intro a R d ha hr hd ar ad rd
  let P := fun u : Finset ↥T => F (u.map f)
  have card : (pivots P a R).card = (pivots F (a.map f) (R.map f)).card := by
    have eq : (pivots P a R).map f = pivots F (a.map f) (R.map f) := by
      ext i
      simp only [pivots,mem_map,mem_filter,P,map_insert,map_erase]
      constructor
      · rintro ⟨j,⟨hj,h⟩,rfl⟩
        exact ⟨⟨j,hj,rfl⟩,h⟩
      · rintro ⟨⟨j,hj,rfl⟩,h⟩
        exact ⟨j,⟨hj,h⟩,rfl⟩
    rw [← eq,card_map]
  change 2*(2*k+5) * (pivots P a R).card ≤ (k+3)*(k+1) * flag (¬ F (insert x (insert y (d.map f))))
  by_cases hn : (pivots P a R).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨ir,fi,fj⟩ := mem_filter.mp hi
    have out {s : Finset ↥T} (h : s.card = k+2) :
        s.map f ∈ (insert x (insert y T)).powersetCard (k+2) :=
      mem_powersetCard.mpr ⟨fun _ hz => mem_insert_of_mem (mem_insert_of_mem (sub s hz)), by rwa [card_map]⟩
    have apart {s : Finset ↥T} (h : Disjoint s d) :
        Disjoint (s.map f) (insert x (insert y (d.map f))) := by
      simp only [disjoint_insert_right]
      exact ⟨notMem_mono (sub s) hx, notMem_mono (sub s) hy,(disjoint_map _).mpr h⟩
    have missing : ¬ F (insert x (insert y (d.map f))) := by
      intro g
      have hs : insert x (insert y (d.map f)) ∈ (insert x (insert y T)).powersetCard (k+2) := by
        refine mem_powersetCard.mpr ⟨insert_subset_insert _ (insert_subset_insert _ (sub d)),?_⟩
        rw [card_insert_of_notMem (by simp [ne,notMem_mono (sub d) hx] : x ∉ insert y (d.map f)),
          card_insert_of_notMem (notMem_mono (sub d) hy),card_map,hd]
      exact hf _ _ _ (out (s := insert i a) (by rw [card_insert_of_notMem (disjoint_right.mp ar ir),ha]))
        (out (s := R.erase i) (by rw [card_erase_of_mem ir,hr]; omega)) hs fi fj g
        ((disjoint_map _).mpr (disjoint_insert_left.mpr ⟨notMem_erase _ _,
          disjoint_of_subset_right (erase_subset _ _) ar⟩))
        (apart (disjoint_insert_left.mpr ⟨disjoint_left.mp rd ir,ad⟩))
        (apart (disjoint_of_subset_left (erase_subset _ _) rd))
    rw [card,flag,ite_eq_left missing,Nat.mul_one]
    exact thin _ _ (sub a) (sub R) (by rwa [card_map]) (by rwa [card_map]) ((disjoint_map _).mpr ar)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty,Nat.mul_zero]
    exact Nat.zero_le _

private noncomputable def loss (F : Edge → Prop) (x y : ℕ) (s : Edge) :=
  flag (¬ F (insert x s)) + flag (¬ F (insert y s))

private theorem cross {F : Edge → Prop} {T : Edge} {x y : ℕ}
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2))
    (e b c : Finset ↥T) (he : e.card = k+2) (hb : b.card = k+1) (hc : c.card = k+1)
    (eb : Disjoint e b) (ec : Disjoint e c) (bc : Disjoint b c)
    (fe : F (e.map (Function.Embedding.subtype _))) :
    2 ≤ loss F x y (b.map (Function.Embedding.subtype _)) +
      loss F x y (c.map (Function.Embedding.subtype _)) := by
  let f : ↥T ↪ ℕ := Function.Embedding.subtype _
  let V := insert x (insert y T)
  have sub (s : Finset ↥T) : s.map f ⊆ T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact i.property
  have tv : T ⊆ V := fun _ hi => mem_insert_of_mem (mem_insert_of_mem hi)
  have ee : e.map f ∈ V.powersetCard (k+2) :=
    mem_powersetCard.mpr ⟨(sub e).trans tv,by rwa [card_map]⟩
  have bound {s t : Finset ↥T} (hs : s.card = k+1) (ht : t.card = k+1)
      (es : Disjoint e s) (et : Disjoint e t) (st : Disjoint s t) :
      1 ≤ flag (¬ F (insert x (s.map f))) + flag (¬ F (insert y (t.map f))) := by
    have sx : insert x (s.map f) ∈ V.powersetCard (k+2) :=
      mem_powersetCard.mpr ⟨insert_subset (mem_insert_self _ _) ((sub s).trans tv),
        by rw [card_insert_of_notMem (notMem_mono (sub s) hx),card_map,hs]⟩
    have ty : insert y (t.map f) ∈ V.powersetCard (k+2) :=
      mem_powersetCard.mpr ⟨insert_subset (mem_insert_of_mem (mem_insert_self _ _)) ((sub t).trans tv),
        by rw [card_insert_of_notMem (notMem_mono (sub t) hy),card_map,ht]⟩
    by_cases fs : F (insert x (s.map f))
    · have ft : ¬ F (insert y (t.map f)) := fun g => hf _ _ _ ee sx ty fe fs g
        (disjoint_insert_right.mpr ⟨notMem_mono (sub e) hx,(disjoint_map _).mpr es⟩)
        (disjoint_insert_right.mpr ⟨notMem_mono (sub e) hy,(disjoint_map _).mpr et⟩)
        (extend_apart ((disjoint_map _).mpr st) (notMem_mono (sub t) hx) (notMem_mono (sub s) hy) ne)
      simp [flag,ft]
    · simp [flag,fs]
  have := bound hb hc eb ec bc
  have := bound hc hb ec eb bc.symm
  change 2 ≤ loss F x y (b.map f) + loss F x y (c.map f)
  unfold loss
  omega

/-- Either a local pivot cap or a global disjoint pair budget suffices.
No shifting is assumed. -/
theorem either_bound {x y : ℕ} {T : Edge} {F : Edge → Prop}
    (size : T.card = 3*(k+1)+2) (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2)) (test : Thin F T k ∨
      Pairs.ordered F T (k+2) ≤ (2*k+3).choose (k+2) *
        ∑ e ∈ T.powersetCard k, flag (¬ F (insert x (insert y e)))) :
    ((insert x (insert y T)).powersetCard (k+2) |>.filter F).card ≤
      (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2) := by
  let f : ↥T ↪ ℕ := Function.Embedding.subtype _
  let g := fun e => flag (F e)
  let G := fun d => flag (¬ F (insert x (insert y d)))
  have eq : univ.map f = T := by
    have z : (univ : Finset ↥T) = T.attach := by ext; simp
    rw [z]; exact attach_map_val
  have convert (i : ℕ) (b : Edge → ℕ) : (∑ e ∈ T.powersetCard i, b e) =
      ∑ e ∈ (univ : Finset ↥T).powersetCard i, b (e.map f) := by
    conv => lhs; rw [← eq, powersetCard_map, sum_map]
    rfl
  have payAll : (∑ e ∈ T.powersetCard (k+2), g e) ≤
      (∑ e ∈ T.powersetCard (k+1), loss F x y e) + ∑ e ∈ T.powersetCard k, G e := by
    rw [convert,convert,convert]
    apply average (X := ↥T) ((Fintype.card_coe T).trans size) (cross hx hy ne hf)
    rcases test with thin|total
    · exact Or.inl (represented hx hy ne hf thin)
    · right
      unfold Budget
      rw [← Pairs.mapped,eq]
      change Pairs.ordered F T (k+2) ≤ (2*k+3).choose (k+2) *
        ∑ e ∈ (univ : Finset ↥T).powersetCard k, G (e.map f)
      rw [← convert]
      exact total
  have single : (∑ e ∈ T.powersetCard (k+1), loss F x y e) +
      (∑ e ∈ T.powersetCard (k+1), g (insert x e)) +
      (∑ e ∈ T.powersetCard (k+1), g (insert y e)) = T.card.choose (k+1) * 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have point (e : Edge) : loss F x y e + g (insert x e) + g (insert y e) = 2 := by
      unfold loss g flag
      split_ifs <;> omega
    simp_rw [point]
    simp
  have both : (∑ e ∈ T.powersetCard k, G e) +
      (∑ e ∈ T.powersetCard k, g (insert x (insert y e))) = T.card.choose k := by
    rw [← sum_add_distrib]
    have point (e : Edge) : G e + g (insert x (insert y e)) = 1 := by
      unfold G g flag
      split_ifs <;> omega
    simp_rw [point]
    simp
  have total : (∑ e ∈ (insert x (insert y T)).powersetCard (k+2), g e) ≤
      (T.card+2).choose (k+2) - T.card.choose (k+2) := by
    rw [Frame.split (by simp [ne,hx] : x ∉ insert y T),Frame.split hy,Frame.split hy,
      Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
    simp only [show k+1+1 = k+2 by rfl]
    omega
  rw [show 3*(k+2)+1 = T.card+2 by omega,show 3*(k+2)-1 = T.card by omega]
  simpa only [g,flag,sum_boole,Nat.cast_id] using total

theorem thin_bound {x y : ℕ} {T : Edge} {F : Edge → Prop}
    (size : T.card = 3*(k+1)+2) (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2)) (thin : Thin F T k) :
    ((insert x (insert y T)).powersetCard (k+2) |>.filter F).card ≤
      (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2) := by
  exact either_bound size hx hy ne hf (Or.inl thin)

theorem heavy_pool {x y : ℕ} {T : Edge} {F : Edge → Prop}
    (size : T.card = 3*(k+1)+2) (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2))
    (big : (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2) <
      ((insert x (insert y T)).powersetCard (k+2) |>.filter F).card) :
    ∃ a R : Edge, a ⊆ T ∧ R ⊆ T ∧ a.card = k+1 ∧ R.card = k+3 ∧ Disjoint a R ∧
      (k+3)*(k+1) < 2*(2*k+5) * (pivots F a R).card := by
  by_contra! h
  exact (not_le.mpr big) (thin_bound size hx hy ne hf h)

/-- Global supersaturation. Every choice of the two vertices must have
strictly more than one full disjoint neighbourhood per missing double-head edge. -/
theorem many_pairs {x y : ℕ} {T : Edge} {F : Edge → Prop}
    (size : T.card = 3*(k+1)+2) (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (hf : Free F (insert x (insert y T)) (k+2))
    (big : (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2) <
      ((insert x (insert y T)).powersetCard (k+2) |>.filter F).card) :
    (2*k+3).choose (k+2) * ((T.powersetCard k).filter fun e => ¬ F (insert x (insert y e))).card <
      Pairs.ordered F T (k+2) := by
  by_contra! h
  apply (not_le.mpr big) (either_bound size hx hy ne hf (Or.inr ?_))
  let H := fun e => ¬ F (insert x (insert y e))
  have eq : (∑ e ∈ T.powersetCard k, flag (H e)) = ((T.powersetCard k).filter H).card := by
    have e := sum_boole (R := ℕ) H (T.powersetCard k)
    rw [Nat.cast_id] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro a _
    by_cases ha : H a <;> simp [flag,ha]
  rw [eq]
  exact h

end MatchingGap.Charge
