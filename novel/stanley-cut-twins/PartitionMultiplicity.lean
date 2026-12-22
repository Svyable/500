import PartitionSupport

namespace CutTwins.Graph.Painted
open CutTwins
open CutTwins.Graph
set_option maxHeartbeats 6000000

/-- Canonical colour-zero copies of the masks are a literal finite list of
all ordinary subsets of deleted edges. -/
def ordinaryMasks (t : Tree) (k : Nat) : List (Mask t) :=
  (ordinaryPaints t 0 k).map mask

theorem mem_ordinaryMasks (m : Mask t) (k : Nat) :
    m ∈ ordinaryMasks t k ↔ cutCount m = k := by
  constructor
  · intro e
    obtain ⟨p,h,hp⟩ := List.mem_map.mp e
    exact hp ▸ (cuts_eq_count p).symm.trans ((mem_ordinaryPaints p 0 k).mp h).2
  · intro h
    let p := fromGraph m (fun _ => 0)
    have e : Valid 0 p := by
      apply (valid_iff 0 p).mpr
      simp [p]
    exact List.mem_map.mpr ⟨p,(mem_ordinaryPaints p 0 k).mpr ⟨e,
      (cuts_fromGraph m _).trans h⟩,fromGraph_mask m _⟩

private theorem mask_inj_zero {p q : Painted t} (hp : Valid 0 p) (hq : Valid 0 q)
    (e : mask p = mask q) : p = q := by
  have h : colour p = colour q := by
    funext x
    have h₁ := range_of_valid p hp x
    have h₂ := range_of_valid q hq x
    omega
  rw [← fromGraph_inverse p, ← fromGraph_inverse q, e,h]

private theorem nodup_mask_zero {L : List (Painted t)} (n : L.Nodup)
    (v : ∀ p ∈ L, Valid 0 p) : (L.map mask).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  induction n with
  | nil => exact List.Pairwise.nil
  | @cons p L h nd ih =>
    apply List.Pairwise.cons
    · intro q hq e
      exact h q hq (mask_inj_zero (v p List.mem_cons_self)
        (v q (List.mem_cons_of_mem p hq)) e)
    · exact ih (fun q hq => v q (List.mem_cons_of_mem p hq))

theorem ordinaryMasks_nodup (t : Tree) (k : Nat) : (ordinaryMasks t k).Nodup := by
  exact nodup_mask_zero (ordinaryPaints_nodup t 0 k)
    (fun p h => ((mem_ordinaryPaints p 0 k).mp h).1)

/-- Match two finite lists whose size labels have the same multiset.
Retain the first order and permute the second list as necessary. -/
theorem match_labels [DecidableEq β] (fa : α → Nat) (fb : β → Nat)
    (A : List α) (B : List β) (p : (A.map fa).Perm (B.map fb)) :
    ∃ L : List (α × β), L.map Prod.fst = A ∧ (L.map Prod.snd).Perm B ∧
      ∀ x ∈ L, fa x.1 = fb x.2 := by
  induction A generalizing B with
  | nil =>
    have e : B = [] := by
      have q := p.length_eq
      simp only [List.length_map, List.length_nil] at q
      exact List.eq_nil_of_length_eq_zero q.symm
    exact ⟨[],rfl,by simp [e],by simp⟩
  | cons a A ih =>
    have m : fa a ∈ B.map fb := p.mem_iff.mp (by simp)
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp m
    have perm := (List.perm_cons_erase hb).map fb
    have h : (A.map fa).Perm ((B.erase b).map fb) := by
      have q := p.trans perm
      simp only [List.map_cons,eb] at q
      exact List.Perm.cons_inv q
    obtain ⟨L,e,f,g⟩ := ih _ h
    refine ⟨(a,b)::L, by simp [e], (List.Perm.cons b f).trans (List.perm_cons_erase hb).symm, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact eb.symm
    · exact g _ hv

abbrev RootOf (m : Mask t) := {x : V t // x ∈ componentRoots m}

structure RootBijection (a : Mask t) (b : Mask u) where
  forward : RootOf a → RootOf b
  backward : RootOf b → RootOf a
  left_inv : ∀ x, backward (forward x) = x
  right_inv : ∀ x, forward (backward x) = x
  sizes : ∀ x, componentSize b (forward x).val = componentSize a x.val

private theorem map_nd_injOn {L : List α} {f : α → β}
    (h : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (e : f x = f y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons v L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact ex.trans ey.symm
    · subst x
      exact False.elim (h.1 (List.mem_map.mpr ⟨y,hy',e.symm⟩))
    · subst y
      exact False.elim (h.1 (List.mem_map.mpr ⟨x,hx',e⟩))
    · exact ih h.2 hx' hy'

/-- Equal ordinary size profiles admit an exact size-preserving bijection
of the component roots. No arbitrary choice of a global labeling is needed. -/
theorem root_bijection (a : Mask t) (b : Mask u)
    (h : (sizeProfile a).Perm (sizeProfile b)) : Nonempty (RootBijection a b) := by
  letI : DecidableEq (V u) := fun x y => Classical.propDecidable (x=y)
  obtain ⟨L,e,f,g⟩ := match_labels (componentSize a) (componentSize b) _ _ h
  have nda : (L.map Prod.fst).Nodup := e.symm ▸ componentRoots_nodup a
  have ndb : (L.map Prod.snd).Nodup := f.nodup_iff.mpr (componentRoots_nodup b)
  have left (x : RootOf a) : ∃ p ∈ L, p.1 = x.val := by
    apply List.mem_map.mp
    rw [e]
    exact x.property
  have right (x : RootOf b) : ∃ p ∈ L, p.2 = x.val := by
    apply List.mem_map.mp
    exact f.mem_iff.mpr x.property
  let F (x : RootOf a) : RootOf b :=
    ⟨(Classical.choose (left x)).2,
      f.mem_iff.mp (List.mem_map.mpr ⟨_,(Classical.choose_spec (left x)).1,rfl⟩)⟩
  let G (x : RootOf b) : RootOf a :=
    ⟨(Classical.choose (right x)).1,
      e ▸ (List.mem_map.mpr ⟨_,(Classical.choose_spec (right x)).1,rfl⟩)⟩
  refine ⟨F,G,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    have e' := map_nd_injOn ndb (Classical.choose_spec (right (F x))).1
      (Classical.choose_spec (left x)).1 (Classical.choose_spec (right (F x))).2
    change (Classical.choose (right (F x))).1 = x.val
    rw [e']
    exact (Classical.choose_spec (left x)).2
  · intro x
    apply Subtype.ext
    have e' := map_nd_injOn nda (Classical.choose_spec (left (G x))).1
      (Classical.choose_spec (right x)).1 (Classical.choose_spec (left (G x))).2
    change (Classical.choose (left (G x))).2 = x.val
    rw [e']
    exact (Classical.choose_spec (right x)).2
  · intro x
    have q := g _ (Classical.choose_spec (left x)).1
    rw [(Classical.choose_spec (left x)).2] at q
    exact q.symm

def rootRef (m : Mask t) (x : V t) : RootOf m :=
  ⟨representative m x,(mem_componentRoots _ _).mpr (representative_is_component_root _ _)⟩

@[simp] theorem rootRef_fixed (m : Mask t) (x : RootOf m) :
    rootRef m x.val = x := Subtype.ext
  ((representative_fixed _ _).mpr ((mem_componentRoots _ _).mp x.property))

theorem rootRef_idem (m : Mask t) (x : V t) :
    rootRef m (representative m x) = rootRef m x := rootRef_fixed m (rootRef m x)

def RootBijection.symm {a : Mask t} {b : Mask u} (e : RootBijection a b) : RootBijection b a :=
  ⟨e.backward,e.forward,e.right_inv,e.left_inv,fun y => by
    have h := e.sizes (e.backward y)
    rw [e.right_inv] at h
    exact h.symm⟩

def transport {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t) : Painted u :=
  fromGraph b (fun y => colour p (e.backward (rootRef b y)).val)

@[simp] theorem transport_mask {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t) :
    mask (transport e p) = b := fromGraph_mask b _

@[simp] theorem transport_colour {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t) (y : V u) :
    colour (transport e p) y = colour p (e.backward (rootRef b y)).val := fromGraph_colour b _ y

theorem transport_valid {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t)
    (h : Valid k p) : Valid k (transport e p) := by
  apply (valid_iff _ _).mpr
  simp only [transport_mask, transport_colour, rootRef_idem]
  exact ⟨fun _ => range_of_valid p h _,fun _ => trivial⟩

theorem transport_inverse {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t)
    (hm : mask p = a) (h : Valid k p) :
    transport e.symm (transport e p) = p := by
  subst a
  calc
    transport e.symm (transport e p) = fromGraph (mask p) (colour p) := by
      unfold transport
      apply congrArg (fromGraph (mask p))
      funext x
      simp only [fromGraph_colour, fromGraph_mask, RootBijection.symm, rootRef_fixed, e.left_inv]
      exact (((valid_iff _ _).mp h).2 x).symm
    _ = p := fromGraph_inverse p

theorem transport_hits {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t)
    (hm : mask p = a) (h : Valid k p)
    (sp : ∀ c ≤ k, ∃ x, colour p x = c) :
    ∀ c ≤ k, ∃ y, colour (transport e p) y = c := by
  subst a
  intro c hc
  obtain ⟨x,ex⟩ := sp c hc
  refine ⟨(e.forward (rootRef (mask p) x)).val,?_⟩
  rw [transport_colour, rootRef_fixed, e.left_inv]
  exact ((((valid_iff _ _).mp h).2 x).symm.trans ex)

theorem transport_histogram {a : Mask t} {b : Mask u} (e : RootBijection a b) (p : Painted t)
    (hm : mask p = a) (h : Valid (cuts p) p) (hc : cutCount b = cuts p)
    (sp : ∀ c ≤ cuts p, ∃ x, colour p x = c) :
    (colourWord (transport e p)).Perm p.colourWord := by
  subst a
  let q := transport e p
  have hq : Valid (cuts p) q := transport_valid e p h
  have sq := transport_hits e p rfl h sp
  have eq : cuts q = cuts p := (cuts_fromGraph b _).trans hc
  apply List.perm_iff_count.mpr
  intro c
  by_cases hb : c ≤ cuts p
  · obtain ⟨x,hx⟩ := sp c hb
    let y := e.forward (rootRef (mask p) x)
    have hy : colour q y.val = c := by
      change colour (transport e p) y.val = c
      rw [transport_colour, rootRef_fixed]
      change colour p (e.backward (e.forward (rootRef (mask p) x))).val = c
      rw [e.left_inv]
      exact ((((valid_iff _ _).mp h).2 x).symm.trans hx)
    have sa := colour_exponent_eq_component_size p h sp x
    have sb := colour_exponent_eq_component_size q (eq.symm ▸ hq) (eq.symm ▸ sq) y.val
    have z : representative (mask q) y.val = y.val := by
      change representative (mask (transport e p)) y.val = y.val
      rw [transport_mask]
      exact (representative_fixed _ _).mpr ((mem_componentRoots _ _).mp y.property)
    rw [hx] at sa
    rw [hy,z,show mask q = b from transport_mask e p] at sb
    change List.count c q.colourWord = List.count c p.colourWord
    rw [sa,sb]
    exact e.sizes (rootRef (mask p) x)
  · have absent {T : Tree} (p' : Painted T) (v : Valid (cuts p) p') : c ∉ p'.colourWord := by
      intro h'
      obtain ⟨x,_,he⟩ := List.mem_map.mp h'
      exact hb (he ▸ range_of_valid p' v x)
    rw [List.count_eq_zero.mpr (absent _ hq), List.count_eq_zero.mpr (absent _ h)]

noncomputable def paletteFiber (a : Mask t) (k : Nat) (sample : List Nat) :
    List (Painted t) := by
  letI : DecidableEq (Mask t) := fun x y => Classical.propDecidable (x=y)
  exact (ordinaryPaints t k k).filter (fun p => decide (mask p = a) && decide (p.colourWord.Perm sample))

theorem mem_paletteFiber {a : Mask t} {p : Painted t} {k : Nat} {sample : List Nat} :
    p ∈ paletteFiber a k sample ↔ Valid k p ∧ cuts p = k ∧
      mask p = a ∧ p.colourWord.Perm sample := by
  simp [paletteFiber,mem_ordinaryPaints, and_assoc]

theorem paletteFiber_nodup (a : Mask t) (k : Nat) (sample : List Nat) :
    (paletteFiber a k sample).Nodup :=
  List.Nodup.sublist List.filter_sublist (ordinaryPaints_nodup t k k)

theorem hits_of_word_perm {p : Painted t} {sample : List Nat} {k : Nat}
    (ep : p.colourWord.Perm sample) (h : ∀ c ≤ k, c ∈ sample) :
    ∀ c ≤ k, ∃ x, colour p x = c := by
  intro c hc
  obtain ⟨x,_,e⟩ := List.mem_map.mp (ep.mem_iff.mpr (h c hc))
  exact ⟨x,e⟩

theorem transport_mem {a : Mask t} {b : Mask u} (e : RootBijection a b) {k : Nat}
    (hb : cutCount b = k) (sample : List Nat) (hs : ∀ c ≤ k, c ∈ sample)
    {p : Painted t} (h : p ∈ paletteFiber a k sample) :
    transport e p ∈ paletteFiber b k sample := by
  obtain ⟨v,cp,mp,hp⟩ := mem_paletteFiber.mp h
  have h' : (colourWord (transport e p)).Perm p.colourWord :=
    transport_histogram e p mp (cp.symm ▸ v) (hb.trans cp.symm)
      (cp.symm ▸ hits_of_word_perm hp hs)
  exact mem_paletteFiber.mpr ⟨transport_valid e p v,
    (cuts_fromGraph b _).trans hb,transport_mask e p,h'.trans hp⟩

private theorem count_nodup [DecidableEq α] {L : List α} (n : L.Nodup) (a : α) :
    L.count a = if a ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons v L ih =>
    obtain ⟨hn,hL⟩ := List.nodup_cons.mp n
    by_cases e : v = a
    · subst v
      rw [List.count_cons_self, List.count_eq_zero.mpr hn]
      simp
    · rw [List.count_cons_of_ne e, ih hL]
      simp [List.mem_cons, Ne.symm e]

theorem palette_fiber_uniform {a : Mask t} {b : Mask u} {k : Nat}
    (ha : cutCount a = k) (hb : cutCount b = k)
    (he : (sizeProfile a).Perm (sizeProfile b)) (sample : List Nat)
    (hs : ∀ c ≤ k, c ∈ sample) :
    (paletteFiber a k sample).length = (paletteFiber b k sample).length := by
  letI : DecidableEq (Painted u) := fun x y => Classical.propDecidable (x=y)
  letI : DecidableEq (Painted t) := fun x y => Classical.propDecidable (x=y)
  obtain ⟨e⟩ := root_bijection a b he
  let F := paletteFiber a k sample
  let G := paletteFiber b k sample
  let T := F.map (transport e)
  have hn : T.Nodup := by
    unfold T List.Nodup
    rw [List.pairwise_map]
    have hF : F.Nodup := paletteFiber_nodup a k sample
    -- The transport is injective on the valid source fibre.
    have inj {p q : Painted t} (hp : p ∈ F) (hq : q ∈ F) (e' : transport e p = transport e q) : p = q := by
      have vp := mem_paletteFiber.mp hp
      have vq := mem_paletteFiber.mp hq
      rw [← transport_inverse e p vp.2.2.1 vp.1, ← transport_inverse e q vq.2.2.1 vq.1, e']
    have simply {L : List (Painted t)} (nd : L.Nodup) (sub : ∀ x ∈ L, x ∈ F) :
        L.Pairwise (fun x y => transport e x ≠ transport e y) := by
      unfold List.Nodup at nd
      induction nd with
      | nil => exact List.Pairwise.nil
      | @cons x L h nd ih =>
        exact .cons (fun y hy e' => h y hy
          (inj (sub x List.mem_cons_self) (sub y (List.mem_cons_of_mem x hy)) e'))
          (ih (fun y hy => sub y (List.mem_cons_of_mem x hy)))
    exact simply hF (fun _ h => h)
  have mem (q : Painted u) : q ∈ T ↔ q ∈ G := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact transport_mem e hb sample hs hp
    · intro h
      have h' := transport_mem e.symm ha sample hs h
      have v := mem_paletteFiber.mp h
      have eq := transport_inverse e.symm q v.2.2.1 v.1
      exact List.mem_map.mpr ⟨transport e.symm q,h',eq⟩
  have perm : T.Perm G := by
    apply List.perm_iff_count.mpr
    intro q
    rw [count_nodup hn, count_nodup (paletteFiber_nodup b k sample)]
    change (if q ∈ T then 1 else 0) = (if q ∈ G then 1 else 0)
    by_cases h : q ∈ T
    · simp [h,(mem _).mp h]
    · have h' : q ∉ G := fun z => h ((mem _).mpr z)
      simp [h,h']
  exact (List.length_map _).symm.trans perm.length_eq

private theorem sum_map_add (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x+g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_map_mul (L : List α) (d : Nat) (f : α → Nat) :
    (L.map (fun x => d*f x)).sum = d*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem countP_as_sum (L : List α) (f : α → Bool) :
    L.countP f = (L.map (fun x => if f x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

/-- Count a finite list by its exact-key fibres, with each key used once. -/
private theorem sum_fibers_length [DecidableEq β] (L : List α) (M : List β) (f : α → β)
    (nd : M.Nodup) (h : ∀ x ∈ L, f x ∈ M) :
    (M.map (fun v => L.countP (fun p => decide (f p = v)))).sum = L.length := by
  induction L with
  | nil =>
    simp only [List.countP_nil,List.length_nil]
    induction M with
    | nil => rfl
    | cons y ys ih =>
      exact (Nat.zero_add _).trans (ih (List.nodup_cons.mp nd).2 (by simp))
  | cons x L ih =>
    simp only [List.countP_cons]
    rw [sum_map_add, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    have h' : (M.map (fun v => if decide (f x = v) = true then 1 else 0)).sum = 1 := by
      rw [← countP_as_sum]
      have : M.countP (fun v => decide (f x = v)) = M.count (f x) := by
        rw [List.count_eq_countP]
        apply List.countP_congr
        intro y _
        simp only [decide_eq_true_eq,beq_iff_eq]
        exact eq_comm
      rw [this, count_nodup nd, if_pos (h x List.mem_cons_self)]
    rw [h']
    rfl

noncomputable def partitionCoeff (t : Tree) (k : Nat) (parts : List Nat) : Nat :=
    (ordinaryMasks t k).countP (fun m => decide ((sizeProfile m).Perm parts))

private theorem histogram_fiber_sum (t : Tree) (k : Nat) (sample : List Nat) :
    histogramCoeff t k k sample =
      ((ordinaryMasks t k).map (fun m => (paletteFiber m k sample).length)).sum := by
  letI : DecidableEq (Mask t) := fun x y => Classical.propDecidable (x=y)
  let L := (ordinaryPaints t k k).filter (fun p => decide (p.colourWord.Perm sample))
  let M := ordinaryMasks t k
  have h : ∀ p ∈ L, mask p ∈ M := by
    intro p hp
    have t' := ((mem_ordinaryPaints p k k).mp (List.mem_filter.mp hp).1).2
    exact (mem_ordinaryMasks _ _).mpr ((cuts_eq_count p).symm.trans t')
  have s := sum_fibers_length L M mask (ordinaryMasks_nodup _ _) h
  have e (m : Mask t) : (paletteFiber m k sample).length =
      L.countP (fun p => decide (mask p = m)) := by
    rw [List.countP_eq_length_filter]
    unfold paletteFiber L
    rw [List.filter_filter]
  simp only [e]
  change histogramCoeff t k k sample = (M.map (fun v => L.countP (fun p => decide (mask p = v)))).sum
  rw [s]
  exact List.countP_eq_length_filter

private theorem fibre_forces_profile {a : Mask t} {b : Mask u} {k : Nat}
    (ha : cutCount a = k) {q : Painted u}
    (h : q ∈ paletteFiber b k (colourWord (fromGraph a (canonicalColour a)))) :
    (sizeProfile b).Perm (sizeProfile a) := by
  let p := fromGraph a (canonicalColour a)
  have cp : cuts p = k := (cuts_fromGraph a _).trans ha
  obtain ⟨vq,cq,mq,pq⟩ := mem_paletteFiber.mp h
  have vp : Valid k p := ha ▸ root_paint_valid a
  have sp : ∀ c ≤ k, ∃ x, colour p x = c := by
    intro c hc
    obtain ⟨x,e⟩ := canonical_surj a c (by simpa [ha] using hc)
    exact ⟨x,by simpa [p] using e⟩
  have sq : ∀ c ≤ k, ∃ x, colour q x = c := by
    apply hits_of_word_perm pq
    intro c hc
    obtain ⟨x,ex⟩ := sp c hc
    exact List.mem_map.mpr ⟨x,mem_addresses x,ex⟩
  have ep := sizeProfile_of_palette p (cp.symm ▸ vp) (cp.symm ▸ sp)
  have eq := sizeProfile_of_palette q (cq.symm ▸ vq) (cq.symm ▸ sq)
  rw [cp,show mask p = a from fromGraph_mask a _] at ep
  rw [cq,mq] at eq
  have E : (List.range (k+1)).map (fun c => q.colourWord.count c) =
      (List.range (k+1)).map (fun c => p.colourWord.count c) :=
    congrArg (fun f => (List.range (k+1)).map f)
      (funext fun c => List.perm_iff_count.mp pq c)
  rw [E] at eq
  exact eq.trans ep.symm

/-- The reference palette gives a common positive fibre count for all
cuts of its component-size partition. Other cuts contribute zero. -/
theorem histogram_factorization (t : Tree) {u : Tree} {k : Nat} (a : Mask u)
    (ha : cutCount a = k) :
    let sample := colourWord (fromGraph a (canonicalColour a))
    let d := (paletteFiber a k sample).length
    0 < d ∧ histogramCoeff t k k sample = d * partitionCoeff t k (sizeProfile a) := by
  let p := fromGraph a (canonicalColour a)
  let sample := colourWord p
  let d := (paletteFiber a k sample).length
  change 0 < d ∧ histogramCoeff t k k sample = d * partitionCoeff t k (sizeProfile a)
  have hp : p ∈ paletteFiber a k sample :=
    mem_paletteFiber.mpr ⟨ha ▸ root_paint_valid a,(cuts_fromGraph a _).trans ha,
      fromGraph_mask a _,List.Perm.refl _⟩
  have pos : 0 < d := by
    cases e : paletteFiber a k sample with
    | nil => rw [e] at hp; simp at hp
    | cons x xs => simp [d,e]
  have hs (c : Nat) (hc : c ≤ k) : c ∈ sample := by
    obtain ⟨x,ex⟩ := canonical_surj a c (by simpa [ha] using hc)
    exact List.mem_map.mpr ⟨x,mem_addresses x,by simpa [p] using ex⟩
  refine ⟨pos,?_⟩
  rw [histogram_fiber_sum, partitionCoeff, countP_as_sum, ← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have c := (mem_ordinaryMasks b k).mp hb
  by_cases e : (sizeProfile b).Perm (sizeProfile a)
  · rw [if_pos (decide_eq_true e), Nat.mul_one]
    exact palette_fiber_uniform c ha e sample hs
  · rw [if_neg (by simp [e]), Nat.mul_zero]
    cases h : paletteFiber b k sample with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ paletteFiber b k sample := h.symm ▸ List.mem_cons_self
      exact False.elim (e (fibre_forces_profile ha hx))

/-- Recover ordinary coefficients from a single palette size. A mask
from either tree supplies the positive common factor. -/
theorem partitionCoeff_of_score {A B : Tree} (k : Nat) (sz : size A = size B)
    (h : ∀ w c, score k w A c k = score k w B c k) (parts : List Nat) :
    partitionCoeff A k parts = partitionCoeff B k parts := by
  have fromMask {U : Tree} (a : Mask U) (ha : cutCount a = k)
      (ep : (sizeProfile a).Perm parts) : partitionCoeff A k parts = partitionCoeff B k parts := by
    have f := histogram_factorization A a ha
    have g := histogram_factorization B a ha
    have hp : 0 < (paletteFiber a k (colourWord (fromGraph a (canonicalColour a)))).length := f.1
    have eq := (f.2.symm.trans (histogramCoeff_of_score k k _ sz h)).trans g.2
    have eq' := Nat.eq_of_mul_eq_mul_left hp eq
    have parts_eq (T : Tree) : partitionCoeff T k (sizeProfile a) = partitionCoeff T k parts := by
      unfold partitionCoeff
      apply List.countP_congr
      intro _ _
      simp only [decide_eq_true_eq]
      exact ⟨fun q => q.trans ep,fun q => q.trans ep.symm⟩
    rw [parts_eq,parts_eq] at eq'
    exact eq'
  by_cases has : ∃ a : Mask A, cutCount a = k ∧ (sizeProfile a).Perm parts
  · obtain ⟨a,ha,ep⟩ := has
    exact fromMask a ha ep
  by_cases hr : ∃ a : Mask B, cutCount a = k ∧ (sizeProfile a).Perm parts
  · obtain ⟨a,ha,ep⟩ := hr
    exact fromMask a ha ep
  have zero {T : Tree} (h' : ¬ ∃ a : Mask T, cutCount a = k ∧ (sizeProfile a).Perm parts) :
      partitionCoeff T k parts = 0 := by
    unfold partitionCoeff
    apply List.countP_eq_zero.mpr
    intro a hm hh
    exact h' ⟨a,(mem_ordinaryMasks _ _).mp hm,of_decide_eq_true hh⟩
  rw [zero has,zero hr]

theorem partitionCoeff_twins (n k : Nat) (h : k < depth n) (parts : List Nat) :
    partitionCoeff (twins n).1 k parts = partitionCoeff (twins n).2 k parts := by
  have sz := Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm)
  exact partitionCoeff_of_score k sz (fun _ c => sharpNear n c k h) parts

/-- Actual ordinary graph counterexample to the predicted minimum for the
30-cut restricted U-polynomial. All size-partition multiplicities agree. -/
theorem witness30_uncoloured :
    size (twins 5).1 = 8191 ∧ size (twins 5).2 = 8191 ∧
    ¬ Nonempty (UnrootedIso (twins 5).1 (twins 5).2) ∧
    (∀ k ≤ 30, ∀ parts, partitionCoeff (twins 5).1 k parts = partitionCoeff (twins 5).2 k parts) ∧
    8191 < 6 * 2^(30/2) - 2 := by
  refine ⟨witness30_support.1,witness30_support.2.1,witness30_support.2.2.1,?_,by decide⟩
  intro k h parts
  exact partitionCoeff_twins 5 k (by change k < 63; omega) parts

private theorem maximal_on_list (f : α → Nat) (L : List α) (h : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  induction L with
  | nil => exact False.elim (h rfl)
  | cons a L ih =>
    by_cases hL : L = []
    · subst L
      refine ⟨a,List.mem_cons_self,?_⟩
      intro y hy
      have e : y = a := by simpa using hy
      rw [e]
      exact Nat.le_refl _
    · obtain ⟨x,hx,hmax⟩ := ih hL
      by_cases e : f a ≤ f x
      · exact ⟨x,List.mem_cons_of_mem _ hx,fun y hy => (List.mem_cons.mp hy).elim
            (fun z => z.symm ▸ e) (hmax y)⟩
      · exact ⟨a,List.mem_cons_self,fun y hy => (List.mem_cons.mp hy).elim
            (fun z => z.symm ▸ Nat.le_refl _) (fun hy => Nat.le_trans (hmax y hy) (by omega))⟩

/-- Every nonempty induced finite subgraph has a vertex with at most one
neighbour in it. This certifies acyclicity, since the vertices of a simple
cycle would all have two distinct neighbours on the cycle. -/
def AcyclicByPeeling (t : Tree) : Prop :=
  ∀ L : List (V t), L ≠ [] →
    ∃ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, Adj (full t) x y → Adj (full t) x z → y = z

theorem full_acyclic (t : Tree) : AcyclicByPeeling t := by
  intro L h
  obtain ⟨x,hx,hl⟩ := maximal_on_list height L h
  exact ⟨x,hx,fun y hy z hz a b => lighter_neighbor_unique a b (hl y hy) (hl z hz)⟩

theorem full_subcubic (x : V t) : (neighbours x).length ≤ 3 := by
  have h := children_arity x
  unfold neighbours
  split
  · omega
  · rw [List.length_cons]; omega

/-- The graph interpretation used by the exact uncoloured coefficients is
finite, ordinary, connected, acyclic, and subcubic. -/
theorem ordinary_subcubic_tree (t : Tree) :
    (∀ x y, Reach (full t) x y) ∧ AcyclicByPeeling t ∧
    (∀ x : V t, (neighbours x).length ≤ 3) :=
  ⟨full_connected,full_acyclic t,full_subcubic⟩

/-- Exact finite counterexample in the ordinary unrooted graph model. -/
theorem conjecture15_falsifier :
    ∃ a b : Tree, size a = 8191 ∧ size b = 8191 ∧
      (∀ x y, Reach (full a) x y) ∧ (∀ x y, Reach (full b) x y) ∧
      AcyclicByPeeling a ∧ AcyclicByPeeling b ∧
      (∀ x : V a, (neighbours x).length ≤ 3) ∧
      (∀ x : V b, (neighbours x).length ≤ 3) ∧
      ¬ Nonempty (UnrootedIso a b) ∧
      (∀ k ≤ 30, ∀ parts, partitionCoeff a k parts = partitionCoeff b k parts) ∧
      8191 < 6 * 2^(30/2) - 2 := by
  let a := (twins 5).1
  let b := (twins 5).2
  obtain ⟨sa,sb,ni,pc,cmp⟩ := witness30_uncoloured
  obtain ⟨ca,aa,da⟩ := ordinary_subcubic_tree a
  obtain ⟨cb,ab,db⟩ := ordinary_subcubic_tree b
  exact ⟨a,b,sa,sb,ca,cb,aa,ab,da,db,ni,pc,cmp⟩

#print axioms conjecture15_falsifier
#print axioms ordinary_subcubic_tree
#print axioms witness30_uncoloured
#print axioms partitionCoeff_twins
#print axioms histogram_factorization
#print axioms palette_fiber_uniform
#print axioms transport_histogram
#print axioms transport_inverse
#print axioms root_bijection
#print axioms match_labels
#print axioms ordinaryMasks_nodup
end CutTwins.Graph.Painted


namespace CutTwins.Graph.Painted
open CutTwins CutTwins.Graph

/-- The determinant tower read as uncoloured ordinary graph counts. -/
theorem book_tower (n : Nat) :
    size (twins n).1 + 1 = 8 * 4^n ∧ size (twins n).2 + 1 = 8 * 4^n ∧
    ¬ Nonempty (UnrootedIso (twins n).1 (twins n).2) ∧
    ∀ k, k + 2 ≤ 2^(n+1) → ∀ parts,
      partitionCoeff (twins n).1 k parts = partitionCoeff (twins n).2 k parts := by
  refine ⟨(twinsSize n).1,(twinsSize n).2,twins_unrooted_noniso n,?_⟩
  intro k hk parts
  have := depth_formula n
  exact partitionCoeff_twins n k (by omega) parts

theorem witness14 :
    ∃ a b : Tree, size a = 511 ∧ size b = 511 ∧
      (∀ x y, Reach (full a) x y) ∧ (∀ x y, Reach (full b) x y) ∧
      AcyclicByPeeling a ∧ AcyclicByPeeling b ∧
      (∀ x : V a, (neighbours x).length ≤ 3) ∧
      (∀ x : V b, (neighbours x).length ≤ 3) ∧
      ¬ Nonempty (UnrootedIso a b) ∧
      (∀ k ≤ 14, ∀ parts, partitionCoeff a k parts = partitionCoeff b k parts) ∧
      511 < 6 * 2^(14/2) - 2 := by
  obtain ⟨sa,sb,ni,pc⟩ := book_tower 3
  obtain ⟨ca,aa,da⟩ := ordinary_subcubic_tree (twins 3).1
  obtain ⟨cb,ab,db⟩ := ordinary_subcubic_tree (twins 3).2
  refine ⟨(twins 3).1,(twins 3).2,by omega,by omega,ca,cb,aa,ab,da,db,ni,?_,by decide⟩
  intro k hk parts
  exact pc k (by change k + 2 ≤ 16; omega) parts

#print axioms book_tower
#print axioms witness14
end CutTwins.Graph.Painted
