import TwelveBase

/-!
# Five fixed probes cannot separate the seventeen switches

With background answers removed, each switch produces the intersection of
two five-bit masks. All sixteen intersections must be distinct and nonzero.
Hence each mask must have at least three set bits. Two prescribed pairs
of masks cover the five positions and no position belongs to all four.

Sorting these pairs leaves 615 first-axis choices. The checked certificate
renames the probes to take each of them to one of nine representatives.
For each representative the remaining test filters second-axis pairs by
whether their eight intersections are distinct, then checks that no two
surviving pairs give sixteen different intersections.
-/

namespace MomentTomography

private def rich : List ℕ := [7,11,13,14,15,19,21,22,23,25,26,27,28,29,30,31]

private def pairs : List (ℕ × ℕ) :=
  rich.flatMap fun a => (rich.filter fun b => a < b && (a ||| b) == 31).map (a, ·)

private def axes : List (List ℕ) :=
  pairs.flatMap fun p => (pairs.filter fun q =>
    p.1 < q.1 && p.2 != q.1 && p.2 != q.2 &&
    (p.1 &&& p.2 &&& q.1 &&& q.2) == 0).map fun q => [p.1,p.2,q.1,q.2]

private def compatible (a : List ℕ) (x : ℕ) : Bool :=
  decide (a.map (· &&& x)).Nodup

private def apart (a : List ℕ) (x y : ℕ) : Bool :=
  a.all fun u => a.all fun v => ((u &&& x) != (v &&& y))

private def goodPair (a : List ℕ) (p : ℕ × ℕ) : Bool :=
  compatible a p.1 && compatible a p.2 && apart a p.1 p.2

private def impossible (a : List ℕ) : Bool :=
  let ps := pairs.filter (goodPair a)
  ps.all fun p => ps.all fun q =>
    !(p.1 < q.1 && (p.1 &&& p.2 &&& q.1 &&& q.2) == 0 &&
      apart a p.1 q.1 && apart a p.1 q.2 && apart a p.2 q.1 && apart a p.2 q.2)

private def word (f : Fin 5 → Bool) : ℕ :=
  (f 0).toNat + (f 1).toNat*2 + (f 2).toNat*4 + (f 3).toNat*8 + (f 4).toNat*16

/-- Representatives modulo permuting the five probe positions and the four labels. -/
private def representatives : List (List ℕ) :=
  [[7, 25, 11, 22],
   [7, 25, 11, 30],
   [7, 25, 14, 23],
   [7, 25, 14, 27],
   [7, 25, 14, 31],
   [7, 25, 15, 30],
   [7, 25, 30, 31],
   [7, 27, 13, 30],
   [7, 27, 29, 30]]

/-- Low five base-five digits give a permutation. The quotient selects one of
the nine representatives. Every entry is checked in the kernel. -/
private def certificates : List ℕ :=
  [2826, 1778, 4615, 2702, 1178, 4115, 2226, 2102, 9160, 11933, 11913, 15038,
   8660, 10741, 10117, 18535, 1654, 4595, 1054, 4095, 11309, 11289, 14414, 10721,
   10097, 18035, 7720, 13846, 7220, 17095, 13222, 16595, 19720, 2926, 1366, 4491,
   2426, 1982, 9136, 12053, 12013, 15138, 2582, 558, 3491, 8636, 10741, 9617,
   18511, 1346, 4471, 11429, 11389, 14514, 434, 3471, 10721, 9597, 18011, 7596,
   13846, 6596, 16971, 12722, 15971, 19096, 9008, 5107, 12053, 24517, 5707, 11933,
   24417, 18507, 8384, 11429, 23897, 11309, 23797, 18007, 17095, 16971, 18972, 27382,
   2402, 1986, 9132, 12153, 12133, 15258, 2902, 742, 3867, 2586, 242, 3367,
   8632, 10117, 9617, 18507, 11529, 11509, 14634, 722, 3847, 222, 3347, 10097,
   9597, 18007, 6972, 13222, 6472, 12722, 16347, 15847, 18972, 5111, 12153, 24641,
   8888, 5711, 11913, 24417, 18511, 11529, 24021, 8264, 11289, 23797, 18011, 16595,
   19096, 16347, 27382, 5235, 12133, 24641, 5835, 12013, 24517, 8788, 18535, 11509,
   24021, 11389, 23897, 8164, 18035, 19720, 15971, 15847, 27382, 15258, 15138, 15038,
   14634, 14514, 14414, 19720, 19096, 18972, 1202, 2678, 4235, 1726, 11957, 1478,
   9040, 11917, 15042, 11361, 8040, 10113, 18415, 2154, 5195, 954, 11321, 8320,
   14446, 10709, 7320, 17695, 4195, 10669, 13794, 10073, 17415, 13198, 16695, 19820,
   1826, 12077, 1358, 9016, 12017, 15142, 582, 2558, 3611, 11361, 8016, 9613,
   18391, 1946, 5071, 334, 11321, 8196, 14446, 10829, 6696, 17571, 10769, 13894,
   3571, 9573, 17391, 12698, 16071, 19196, 12077, 4483, 24513, 11957, 5683, 24413,
   18383, 7884, 10709, 17695, 10829, 17571, 23273, 23173, 17383, 18948, 26758, 2778,
   738, 3863, 2566, 238, 3363, 8008, 10113, 9613, 18383, 11029, 11009, 14134,
   198, 10073, 6948, 13198, 698, 9573, 6448, 12698, 3823, 3323, 17383, 16323,
   15823, 18948, 8892, 5691, 11917, 24413, 18391, 11029, 23521, 10669, 16695, 7644,
   17391, 19196, 23173, 16323, 26758, 5815, 12017, 24513, 8792, 18415, 11009, 23521,
   7544, 17415, 19820, 10769, 16071, 23273, 15823, 26758, 15142, 15042, 14134, 13794,
   19820, 13894, 19196, 18948, 1102, 11961, 978, 11941, 8940, 15066, 11357, 10733,
   7440, 18315, 2054, 4335, 1454, 8420, 11297, 14422, 7920, 10089, 17795, 4315,
   10673, 13798, 10069, 17295, 13194, 16815, 19940, 482, 2538, 3607, 11357, 7392,
   9733, 18267, 214, 11297, 8172, 14422, 1922, 5047, 10329, 6672, 17547, 10269,
   13394, 9673, 12798, 3547, 16767, 16047, 19172, 11961, 5663, 24433, 18263, 10089,
   17795, 7264, 10329, 17547, 22773, 16763, 19048, 22573, 26138, 358, 2542, 3483,
   10733, 7388, 9733, 18263, 194, 10673, 7548, 13798, 10429, 10389, 13514, 1298,
   6548, 9673, 12798, 4423, 16923, 3423, 16763, 15923, 19048, 11941, 5667, 24433,
   18267, 10069, 17295, 10429, 22897, 7144, 16767, 19172, 16923, 22573, 26138, 8816,
   18315, 6944, 16815, 19940, 10389, 22897, 10269, 16047, 22773, 15923, 26138, 15066,
   13194, 19940, 13514, 13394, 19172, 19048, 11477, 10853, 6816, 18191, 1334, 8396,
   11397, 14522, 1934, 3711, 7896, 9589, 17771, 10773, 13898, 3691, 9569, 17271,
   12694, 16191, 19316, 11477, 10353, 6792, 18167, 714, 8272, 11397, 14522, 1914,
   3707, 7272, 9709, 17647, 10273, 13398, 9669, 12794, 3667, 16647, 16167, 19292,
   18163, 9589, 17771, 9709, 17647, 6664, 16163, 19288, 22173, 22073, 25538, 10853,
   10353, 6788, 18163, 694, 7648, 10773, 13898, 1294, 7148, 10273, 13398, 9809,
   9789, 12914, 3683, 17023, 3663, 16523, 16163, 19288, 18167, 9569, 17271, 6544,
   16167, 19292, 9809, 22297, 17023, 22073, 25538, 18191, 6444, 16191, 19316, 9669,
   16647, 9789, 22297, 16523, 22173, 25538, 12694, 19316, 12794, 19292, 12914, 19288,
   4459, 23889, 5059, 23789, 17759, 23269, 23169, 17259, 18944, 26634, 3839, 23889,
   5039, 23809, 17639, 22769, 16639, 19044, 22569, 26014, 3339, 23789, 3459, 23809,
   17539, 16039, 19164, 22169, 22069, 25414, 17759, 17639, 17539, 25894, 25294, 25194,
   3819, 23269, 4419, 22769, 17019, 16519, 19164, 23209, 22589, 25894, 3319, 23169,
   16919, 15919, 19044, 3559, 22169, 23209, 22089, 25294, 17259, 16919, 26014, 17019,
   25414, 25194, 16319, 15819, 18944, 3419, 22569, 3539, 22069, 22589, 22089, 25194,
   16319, 26634, 16639, 16519, 25414, 25294, 15819, 26634, 15919, 26014, 16039, 25894,
   18944, 19044, 19164]

private def perm5 (w : ℕ) (i : Fin 5) : Fin 5 :=
  ⟨(w / 5^i.val) % 5, Nat.mod_lt _ (by decide)⟩

private def rep5 (w : ℕ) :=
  representatives[w / 3125 % 9]'(Nat.mod_lt _ (by decide : 0 < 9))

private def rename (w x : ℕ) : ℕ :=
  word fun i => x.testBit (perm5 w i).val

private def verify5 (a : List ℕ) (w : ℕ) : Bool :=
  decide (∀ i : Fin 5, ∃ j : Fin 5, perm5 w j = i) &&
  (rep5 w).all (fun x => (a.map (rename w)).contains x)

private def verifyAll : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, w::ws => verify5 a w && verifyAll as ws

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem validCertificates : verifyAll axes certificates = true := by decide +kernel

private theorem checkRep0 : impossible [7, 25, 11, 22] = true := by decide +kernel
private theorem checkRep1 : impossible [7, 25, 11, 30] = true := by decide +kernel
private theorem checkRep2 : impossible [7, 25, 14, 23] = true := by decide +kernel
private theorem checkRep3 : impossible [7, 25, 14, 27] = true := by decide +kernel
private theorem checkRep4 : impossible [7, 25, 14, 31] = true := by decide +kernel
private theorem checkRep5 : impossible [7, 25, 15, 30] = true := by decide +kernel
private theorem checkRep6 : impossible [7, 25, 30, 31] = true := by decide +kernel
private theorem checkRep7 : impossible [7, 27, 13, 30] = true := by decide +kernel
private theorem checkRep8 : impossible [7, 27, 29, 30] = true := by decide +kernel

private theorem checkTable : representatives.all impossible = true := by
  simp [representatives, checkRep0, checkRep1, checkRep2, checkRep3, checkRep4, checkRep5,
    checkRep6, checkRep7, checkRep8]

private def axis (r : Fin 5 → Fin 12) (p : Fin 4) :=
  word fun i => hard12.base (r i) ^^ hard12.alt p (r i)

private theorem word_spec (f : Fin 5 → Bool) :
    word f < 32 ∧ ∀ i : Fin 5, (word f).testBit i.val = f i := by
  have check : ∀ a b c d e : Bool,
      let w := a.toNat + b.toNat*2 + c.toNat*4 + d.toNat*8 + e.toNat*16
      w < 32 ∧ w.testBit 0 = a ∧ w.testBit 1 = b ∧ w.testBit 2 = c ∧
        w.testBit 3 = d ∧ w.testBit 4 = e := by decide +kernel
  obtain ⟨lt,h0,h1,h2,h3,h4⟩ := check (f 0) (f 1) (f 2) (f 3) (f 4)
  refine ⟨lt, fun i => ?_⟩
  fin_cases i <;> assumption

private theorem axis_shape (r : Fin 5 → Fin 12) :
    (axis r 0 ||| axis r 3) = 31 ∧ (axis r 1 ||| axis r 2) = 31 ∧
    (axis r 0 &&& axis r 3 &&& axis r 1 &&& axis r 2) = 0 := by
  have h : ∀ i : Fin 12,
      let f := fun p => hard12.base i ^^ hard12.alt p i
      (f 0 || f 3) = true ∧ (f 1 || f 2) = true ∧ (f 0 && f 3 && f 1 && f 2) = false :=
    by decide +kernel
  have eq : ∀ {x y : ℕ}, x < 2^5 → y < 2^5 →
      (∀ i : Fin 5, x.testBit i.val = y.testBit i.val) → x = y := by
    intro x y hx hy e
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 5
    · exact e ⟨i,hi⟩
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx he),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy he)]
  have full : ∀ i : Fin 5, Nat.testBit 31 i.val = true := by decide
  have bit' (i : Fin 5) (p : Fin 4) : (axis r p).testBit i.val =
      (hard12.base (r i) ^^ hard12.alt p (r i)) := (word_spec _).2 i
  have small (p : Fin 4) : axis r p < 2^5 := (word_spec _).1
  refine ⟨eq (Nat.or_lt_two_pow (small _) (small _)) (by decide) ?_,
    eq (Nat.or_lt_two_pow (small _) (small _)) (by decide) ?_,
    eq (Nat.and_lt_two_pow _ (small _)) (by decide) ?_⟩
  · intro i
    rw [Nat.testBit_or, bit', bit', full]
    exact (h (r i)).1
  · intro i
    rw [Nat.testBit_or, bit', bit', full]
    exact (h (r i)).2.1
  · intro i
    simp only [Nat.testBit_and, bit', Nat.zero_testBit]
    exact (h (r i)).2.2

private theorem in_rich (a : ℕ) (ha : a < 32) (b : Fin 4 → ℕ)
    (hi : Function.Injective (fun i => a &&& b i)) (hn : ∀ i, a &&& b i ≠ 0) :
    a ∈ rich := by
  let sub := fun x : ℕ => (List.range 32).filter fun y => y != 0 && (x &&& y) == y
  have check : ∀ x ∈ List.range 32, 4 ≤ (sub x).length → x ∈ rich := by
    unfold sub
    decide +kernel
  apply check a (List.mem_range.mpr ha)
  let f := fun i => a &&& b i
  have h : [f 0,f 1,f 2,f 3].Nodup := by
    change Function.Injective f at hi
    simp [hi.eq_iff]
  apply h.length_le_of_subset
  have mem (i : Fin 4) : f i ∈ sub a := by
    simp only [f, sub, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq]
    exact ⟨lt_of_le_of_lt Nat.and_le_left ha, hn i, by rw [← Nat.and_assoc, Nat.and_self]⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> apply mem

private def Shape (f : Fin 4 → ℕ) (x y z t : ℕ) : Prop :=
  (x,y) ∈ pairs ∧ (z,t) ∈ pairs ∧ x < z ∧ (x &&& y &&& z &&& t) = 0 ∧
  [x,y,z,t].Nodup ∧ ∀ u ∈ [x,y,z,t], ∃ i, f i = u

private theorem sorted_axis (r : Fin 5 → Fin 12)
    (hi : Function.Injective (axis r)) (hr : ∀ i, axis r i ∈ rich) :
    ∃ x y z t, Shape (axis r) x y z t := by
  let f := axis r
  obtain ⟨h1,h2,h3⟩ := axis_shape r
  change Function.Injective f at hi
  have base : [f 0,f 3,f 1,f 2].Nodup := by simp [hi.eq_iff]
  have all' : ∀ u ∈ [f 0,f 3,f 1,f 2], ∃ i, axis r i = u := by
    intro u h
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  have aux (x y z t : ℕ) (perm : [x,y,z,t].Perm [f 0,f 3,f 1,f 2])
      (hx : x ||| y = 31) (hz : z ||| t = 31) (ha : x &&& y &&& z &&& t = 0)
      (xy : x < y) (zt : z < t) (xz : x < z) : ∃ a b c d, Shape f a b c d := by
    have mem (u) (hu : u ∈ [x,y,z,t]) := all' u (perm.mem_iff.mp hu)
    have hr' (u) (hu : u ∈ [x,y,z,t]) : u ∈ rich := by
      obtain ⟨i,rfl⟩ := mem u hu
      exact hr i
    have pair (a b) (h : a ||| b = 31) (lt : a < b) (i : a ∈ rich) (j : b ∈ rich) :
        (a,b) ∈ pairs :=
      List.mem_flatMap.mpr ⟨a,i,List.mem_map.mpr ⟨b,List.mem_filter.mpr
        ⟨j,by simp [h,lt]⟩,rfl⟩⟩
    exact ⟨x,y,z,t, pair x y hx xy (hr' _ (by simp)) (hr' _ (by simp)),
      pair z t hz zt (hr' _ (by simp)) (hr' _ (by simp)), xz, ha,
      perm.nodup_iff.mpr base, mem⟩
  have aux2 (x y z t : ℕ) (perm : [x,y,z,t].Perm [f 0,f 3,f 1,f 2])
      (hx : x ||| y = 31) (hz : z ||| t = 31) (ha : (x &&& y) &&& (z &&& t) = 0)
      (xy : x < y) (zt : z < t) : ∃ a b c d, Shape f a b c d := by
    have ne : x ≠ z := by
      have h := perm.nodup_iff.mpr base
      simp at h
      exact h.1.2.1
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact aux x y z t perm hx hz (by rw [Nat.and_assoc (x &&& y), ha]) xy zt lt
    · have flip : [z,t,x,y].Perm [x,y,z,t] := List.perm_append_comm (l₁ := [z,t]) (l₂ := [x,y])
      exact aux z t x y (flip.trans perm) hz hx
        (by rw [Nat.and_assoc (z &&& t), Nat.and_comm (z &&& t), ha]) zt xy lt
  change f 0 ||| f 3 = 31 at h1
  change f 1 ||| f 2 = 31 at h2
  change f 0 &&& f 3 &&& f 1 &&& f 2 = 0 at h3
  rw [Nat.and_assoc (f 0 &&& f 3)] at h3
  have p1 : [f 3,f 0,f 1,f 2].Perm [f 0,f 3,f 1,f 2] := .swap _ _ _
  have p2 (a b : ℕ) : [a,b,f 2,f 1].Perm [a,b,f 1,f 2] := .cons _ (.cons _ (.swap _ _ _))
  rcases lt_or_gt_of_ne (hi.ne (show (0 : Fin 4) ≠ 3 by decide)) with xy|xy <;>
    rcases lt_or_gt_of_ne (hi.ne (show (1 : Fin 4) ≠ 2 by decide)) with zt|zt
  · exact aux2 _ _ _ _ (.refl _) h1 h2 h3 xy zt
  · exact aux2 _ _ _ _ (p2 _ _) h1 (by rw [Nat.or_comm, h2])
      (by rw [Nat.and_comm (f 2), h3]) xy zt
  · exact aux2 _ _ _ _ p1 (by rw [Nat.or_comm, h1]) h2
      (by rw [Nat.and_comm (f 3), h3]) xy zt
  · exact aux2 _ _ _ _ ((p2 _ _).trans p1) (by rw [Nat.or_comm, h1])
      (by rw [Nat.or_comm, h2]) (by rw [Nat.and_comm (f 2), Nat.and_comm (f 3), h3]) xy zt

private theorem cert_mem (l : List (List ℕ)) (ws : List ℕ) (a : List ℕ)
    (ok : verifyAll l ws = true) (ha : a ∈ l) : ∃ w, verify5 a w = true := by
  induction l generalizing ws with
  | nil => simp at ha
  | cons x xs ih =>
    cases ws with
    | nil => simp [verifyAll] at ok
    | cons w ws =>
      rw [verifyAll, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨w,ok.1⟩
      · exact ih _ ok.2 h

private def Separated (r c : Fin 5 → Fin 12) :=
  Function.Injective (fun p : Option (Fin 4 × Fin 4) =>
    fun i : Fin 5 => switchGrid hard12 hard12 p (r i) (c i))

private theorem distinct_masks (r c : Fin 5 → Fin 12) (hi : Separated r c) :
    (∀ a b u v, axis r a &&& axis c b = axis r u &&& axis c v → a = u ∧ b = v) ∧
    (∀ a b, axis r a &&& axis c b ≠ 0) := by
  unfold Separated at hi
  let f := axis r
  let g := axis c
  have eq (a b : Fin 4) (i : Fin 5) :
      switchGrid hard12 hard12 (some (a,b)) (r i) (c i) =
      (switchGrid hard12 hard12 none (r i) (c i) ^^ (f a &&& g b).testBit i.val) := by
    unfold f g axis
    rw [Nat.testBit_and, (word_spec _).2 i, (word_spec _).2 i]
    rfl
  have inj (a b u v : Fin 4) (h : f a &&& g b = f u &&& g v) : a = u ∧ b = v := by
    have e : some (a,b) = some (u,v) := hi (funext fun i => by dsimp only; rw [eq, eq, h])
    simpa using e
  have nz (a b : Fin 4) : f a &&& g b ≠ 0 := by
    intro h
    have e : some (a,b) = none := hi (funext fun i => by dsimp only; rw [eq,h]; simp)
    contradiction
  exact ⟨inj,nz⟩

private theorem rep_impossible (r c : Fin 5 → Fin 12) (hi : Separated r c)
    (A : List ℕ) (ax : A ∈ representatives)
    (mem : ∀ i ∈ A, ∃ j, axis r j = i) : False := by
  have all_nd : ∀ x ∈ representatives, x.Nodup := by decide +kernel
  have nd := all_nd A ax
  let f := axis r
  let g := axis c
  obtain ⟨inj,nz⟩ := distinct_masks r c hi
  have gi : Function.Injective g :=
    fun {b v} h => (inj 0 b 0 v (by change f 0 &&& g b = f 0 &&& g v; rw [h])).2
  obtain ⟨x,y,z,t, xy,zt,xz,zero,nd',mem'⟩ := sorted_axis c gi (fun j =>
    in_rich (g j) (word_spec _).1 f (fun {i k} h => (inj i j k j
      (by change f i &&& g j = f k &&& g j; rw [Nat.and_comm, Nat.and_comm (f k)]; exact h)).1)
      (fun i => by rw [Nat.and_comm]; exact nz i j))
  let B := [x,y,z,t]
  have uniq (i) (ii : i ∈ A) (j) (jj : j ∈ B) (k) (kk : k ∈ A) (l) (ll : l ∈ B)
      (h : i &&& j = k &&& l) : i = k ∧ j = l := by
    obtain ⟨i',rfl⟩ := mem i ii
    obtain ⟨j',rfl⟩ := mem' j jj
    obtain ⟨k',rfl⟩ := mem k kk
    obtain ⟨l',rfl⟩ := mem' l ll
    obtain ⟨rfl,rfl⟩ := inj i' j' k' l' h
    exact ⟨rfl,rfl⟩
  have ok (j) (jj : j ∈ B) : compatible A j = true :=
    decide_eq_true (nd.map_on (fun i ii k kk h => (uniq i ii j jj k kk j jj h).1))
  have ap (j l) (jj : j ∈ B) (ll : l ∈ B) (ne : j ≠ l) : apart A j l = true := by
    apply List.all_eq_true.mpr
    intro i ii
    apply List.all_eq_true.mpr
    exact fun k kk => bne_iff_ne.mpr (fun h => ne (uniq i ii j jj k kk l ll h).2)
  simp at nd'
  have p : (x,y) ∈ pairs.filter (goodPair A) := List.mem_filter.mpr ⟨xy, by
    have xx : x ∈ B := by simp [B]
    have yy : y ∈ B := by simp [B]
    simp [goodPair,ok _ xx,ok _ yy,ap x y xx yy nd'.1.1]⟩
  have q : (z,t) ∈ pairs.filter (goodPair A) := List.mem_filter.mpr ⟨zt, by
    have zz : z ∈ B := by simp [B]
    have tt : t ∈ B := by simp [B]
    simp [goodPair,ok _ zz,ok _ tt,ap z t zz tt nd'.2.2]⟩
  have bad := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checkTable A ax) _ p) _ q
  have xx : x ∈ B := by simp [B]
  have yy : y ∈ B := by simp [B]
  have zz : z ∈ B := by simp [B]
  have tt : t ∈ B := by simp [B]
  simp [xz,zero,ap x z xx zz nd'.1.2.1,ap x t xx tt nd'.1.2.2,
    ap y z yy zz nd'.2.1.1,ap y t yy tt nd'.2.1.2] at bad

/-- Every five fixed readings collide on the seventeen rectangular switches. -/
theorem five_intersections_fail (r c : Fin 5 → Fin 12) :
    ¬ Function.Injective (fun p : Option (Fin 4 × Fin 4) =>
      fun i : Fin 5 => switchGrid hard12 hard12 p (r i) (c i)) := by
  intro hi
  let f := axis r
  let g := axis c
  obtain ⟨inj,nz⟩ := distinct_masks r c hi
  have fi : Function.Injective f :=
    fun {a u} h => (inj a 0 u 0 (by change f a &&& g 0 = f u &&& g 0; rw [h])).1
  obtain ⟨a,b,d,e, ab,de,ad,hzero,nd,mem⟩ := sorted_axis r fi (fun i =>
    in_rich (f i) (word_spec _).1 g (fun {_ _} h => (inj _ _ _ _ h).2) (nz i))
  let A := [a,b,d,e]
  have ax : A ∈ axes := by
    simp at nd
    exact List.mem_flatMap.mpr ⟨(a,b), ab, List.mem_map.mpr ⟨(d,e),
      List.mem_filter.mpr ⟨de, by simp [ad,hzero,nd]⟩,rfl⟩⟩
  obtain ⟨w,hw⟩ := cert_mem _ _ A validCertificates ax
  rw [verify5, Bool.and_eq_true, decide_eq_true_eq] at hw
  have sep : Separated (r ∘ perm5 w) (c ∘ perm5 w) := by
    intro u v he
    apply hi
    funext i
    obtain ⟨j,rfl⟩ := hw.1 i
    exact congrFun he j
  apply rep_impossible _ _ sep (rep5 w) (by unfold rep5; apply List.getElem_mem)
  intro i hii
  have hm : i ∈ A.map (rename w) := List.contains_iff_mem.mp
    (List.all_eq_true.mp hw.2 i hii)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,rfl⟩ := mem x hx
  refine ⟨j, ?_⟩
  unfold rename axis
  congr 1
  funext k
  exact ((word_spec (fun i => hard12.base (r i) ^^ hard12.alt j (r i))).2 (perm5 w k)).symm

#print axioms five_intersections_fail
end MomentTomography
