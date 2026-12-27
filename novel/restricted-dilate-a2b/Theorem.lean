import SideBound

/-!
Assembly of the restricted dilate bound, sharpness, and negative controls.
-/

namespace RestrictedDilate

theorem short_mem_evenChain {A : List Int} (hA : A ≠ []) {z : Int}
    (hz : z ∈ shortEvenChain A hA) : z ∈ evenChain A hA := by
  have hz' : z ∈ nonzero A ∨
      z ∈ ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).map
        (fun x => x + A.getLast hA) := by
    simpa [shortEvenChain] using hz
  cases hz' with
  | inl h =>
    simp [evenChain, h]
  | inr h =>
    rcases List.mem_map.1 h with ⟨x, hx, rfl⟩
    have hxpos : x ∈ posHalves A := (List.mem_filter.1 hx).1
    have : x + A.getLast hA ∈ upperEven A hA := mem_upperEven.2 ⟨x, hxpos, rfl⟩
    simp [evenChain, this]

theorem exists_extra_S0 {A : List Int} (hA : A ≠ [])
    (hnot : ¬ ∀ z ∈ rawS0 A, z ∈ evenChain A hA) :
    ∃ z, z ∈ rawS0 A ∧ z ∉ evenChain A hA := by
  classical
  have := Classical.not_forall.1 hnot
  rcases this with ⟨z, hz⟩
  have hz' := Classical.not_imp.1 hz
  exact ⟨z, hz'.1, hz'.2⟩

theorem even_extra_chain_bound {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hnn : ∀ x ∈ A, 0 ≤ x)
    (heven : A.getLast hA % 2 = 0) (hlong : 2 ≤ A.length)
    (hnot : ¬ ∀ z ∈ rawS0 A, z ∈ evenChain A hA) :
    (halves A).length + A.length ≤ (rawS0 A).eraseDups.length + 2 := by
  rcases exists_extra_S0 hA hnot with ⟨z, hzS, hznot⟩
  let chain := shortEvenChain A hA ++ [z]
  have hshort := shortEvenChain_nodup hs hA hnn
  have hzshort : z ∉ shortEvenChain A hA := by
    intro h
    exact hznot (short_mem_evenChain hA h)
  have hnd : chain.Nodup := by
    refine List.nodup_append.2 ⟨hshort, by simp, ?_⟩
    intro a ha b hb
    have hbz : b = z := by simpa using hb
    intro heq
    exact hzshort (hbz ▸ heq ▸ ha)
  have hsub : ∀ w ∈ chain, w ∈ rawS0 A := by
    intro w hw
    have hw' : w ∈ shortEvenChain A hA ∨ w ∈ [z] := by
      simpa [chain] using hw
    cases hw' with
    | inl h => exact shortEvenChain_subset hs hA hhead heven w h
    | inr h =>
      have : w = z := by simpa using h
      simpa [this] using hzS
  have hle : chain.length ≤ (rawS0 A).eraseDups.length :=
    length_le_of_nodup_subset hnd (fun w hw => List.mem_eraseDups.2 (hsub w hw))
  have hlen : chain.length = (shortEvenChain A hA).length + 1 := by simp [chain]
  have hshortLen := shortEvenChain_length hs hA hhead heven hlong
  omega

theorem even_full_chain_bound {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hnn : ∀ x ∈ A, 0 ≤ x)
    (hodd : A.getLast hA % 2 = 1) :
    (halves A).length + A.length ≤ (rawS0 A).eraseDups.length + 2 := by
  have hnd := evenChain_nodup hs hA hnn
  have hsub := evenChain_subset_rawS0_of_odd hA hhead hodd
  have hle : (evenChain A hA).length ≤ (rawS0 A).eraseDups.length :=
    length_le_of_nodup_subset hnd (fun w hw => List.mem_eraseDups.2 (hsub w hw))
  have hlen := evenChain_length hs hA hhead
  have hk : 1 ≤ A.length := by
    cases A with
    | nil => cases hA rfl
    | cons a as => simp
  have he : 1 ≤ (halves A).length := by
    have hmem : (0 : Int) ∈ halves A := zero_mem_halves hA hhead
    cases hlenH : (halves A).length with
    | zero =>
      have hempty : halves A = [] := List.eq_nil_of_length_eq_zero hlenH
      simp [hempty] at hmem
    | succ n => omega
  omega

theorem odd_chain_bound {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hnn : ∀ x ∈ A, 0 ≤ x)
    (hodds : odds A ≠ []) (heven : A.getLast hA % 2 = 0) :
    (oddIdx A).length + A.length ≤ (rawS1 A).eraseDups.length + 2 := by
  have hnd := oddChain_nodup hs hA hodds hnn heven
  have hsub := oddChain_subset hA hodds heven
  have hle : (oddChain A hA hodds).length ≤ (rawS1 A).eraseDups.length :=
    length_le_of_nodup_subset hnd (fun w hw => List.mem_eraseDups.2 (hsub w hw))
  have hlen := oddChain_length hs hA hodds hhead
  omega

theorem side_sums_bound {A : List Int}
    (h0 : (halves A).length + A.length ≤ (rawS0 A).eraseDups.length + 2)
    (h1 : (oddIdx A).length + A.length ≤ (rawS1 A).eraseDups.length + 2) :
    3 * A.length ≤ rcard A + 4 := by
  let evenVals := (rawS0 A).eraseDups.map fun z => 2 * z
  let oddVals := (rawS1 A).eraseDups.map fun z => 2 * z + 1
  have hnd0 : (rawS0 A).eraseDups.Nodup := nodup_eraseDups _
  have hnd1 : (rawS1 A).eraseDups.Nodup := nodup_eraseDups _
  have hnde : evenVals.Nodup :=
    List.Pairwise.map (fun z => 2 * z) (fun a b hne heq => hne (by omega)) hnd0
  have hndo : oddVals.Nodup :=
    List.Pairwise.map (fun z => 2 * z + 1) (fun a b hne heq => hne (by omega)) hnd1
  have hvals : (evenVals ++ oddVals).Nodup := by
    refine List.nodup_append.2 ⟨hnde, hndo, ?_⟩
    intro a ha b hb
    rcases List.mem_map.1 ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.1 hb with ⟨y, hy, rfl⟩
    omega
  have hmem : ∀ w ∈ evenVals ++ oddVals, w ∈ rawSums A := by
    intro w hw
    have hw' : w ∈ evenVals ∨ w ∈ oddVals := by simpa using hw
    cases hw' with
    | inl h =>
      rcases List.mem_map.1 h with ⟨z, hz, rfl⟩
      exact even_sum_of_S0 (List.mem_eraseDups.1 hz)
    | inr h =>
      rcases List.mem_map.1 h with ⟨z, hz, rfl⟩
      exact odd_sum_of_S1 (List.mem_eraseDups.1 hz)
  have hle := length_le_rcard hvals hmem
  have hlen : (evenVals ++ oddVals).length =
      (rawS0 A).eraseDups.length + (rawS1 A).eraseDups.length := by
    simp [evenVals, oddVals]
  have hpar := length_evens_odds A
  have hhalf : (halves A).length = (evens A).length := halves_length A
  have hodd : (oddIdx A).length = (odds A).length := oddIdx_length A
  omega

theorem reflect_nonneg {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (_hhead : A.head hA = 0) {x : Int} (hx : x ∈ reflect A hA) : 0 ≤ x := by
  have hpre : A.getLast hA - x ∈ A := mem_reflect.1 hx
  have hle := le_getLast_of_sorted hs hA hpre
  omega

theorem mem_halves_reflect {A : List Int} (_hs : IsSet A) (hA : A ≠ [])
    (_hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) {x : Int} :
    x ∈ halves (reflect A hA) ↔
      ∃ o ∈ A, o % 2 = 1 ∧ (A.getLast hA - o) / 2 = x := by
  constructor
  · intro hx
    rcases mem_halves.1 hx with ⟨e, he, heven, rfl⟩
    have ho : A.getLast hA - e ∈ A := mem_reflect.1 he
    have hodd : (A.getLast hA - e) % 2 = 1 := by omega
    refine ⟨A.getLast hA - e, ho, hodd, ?_⟩
    have : A.getLast hA - (A.getLast hA - e) = e := by omega
    simp [this]
  · intro hx
    rcases hx with ⟨o, ho, hodd, rfl⟩
    have he : A.getLast hA - o ∈ reflect A hA := by
      refine mem_reflect.2 ?_
      have : A.getLast hA - (A.getLast hA - o) = o := by omega
      simpa [this] using ho
    have heven : (A.getLast hA - o) % 2 = 0 := by omega
    exact mem_halves.2 ⟨_, he, heven, rfl⟩

def reflectHalf (A : List Int) (hA : A ≠ []) (y : Int) : Int :=
  (A.getLast hA - 1) / 2 - y

theorem reflectHalf_mem {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) {y : Int}
    (hy : y ∈ oddIdx A) : reflectHalf A hA y ∈ halves (reflect A hA) := by
  rcases mem_oddIdx.1 hy with ⟨o, ho, hodd, rfl⟩
  refine (mem_halves_reflect hs hA hhead hoddLast).2 ⟨o, ho, hodd, ?_⟩
  have hlast : (A.getLast hA - 1) / 2 * 2 = A.getLast hA - 1 :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  have ho2 : (o - 1) / 2 * 2 = o - 1 :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  have he2 : (A.getLast hA - o) / 2 * 2 = A.getLast hA - o :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  change (A.getLast hA - o) / 2 = (A.getLast hA - 1) / 2 - (o - 1) / 2
  omega

theorem oddIdx_of_reflectHalf {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) {x : Int}
    (hx : x ∈ halves (reflect A hA)) :
    reflectHalf A hA x ∈ oddIdx A ∧ reflectHalf A hA (reflectHalf A hA x) = x := by
  rcases (mem_halves_reflect hs hA hhead hoddLast).1 hx with ⟨o, ho, hodd, hxeq⟩
  have hlast : (A.getLast hA - 1) / 2 * 2 = A.getLast hA - 1 :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  have ho2 : (o - 1) / 2 * 2 = o - 1 :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  have he2 : (A.getLast hA - o) / 2 * 2 = A.getLast hA - o :=
    Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
  have hx' : x = (A.getLast hA - 1) / 2 - (o - 1) / 2 := by
    rw [← hxeq]
    omega
  constructor
  · have : reflectHalf A hA x = (o - 1) / 2 := by
      dsimp [reflectHalf]
      omega
    simpa [this] using mem_oddIdx.2 ⟨o, ho, hodd, rfl⟩
  · dsimp [reflectHalf]
    omega

theorem halves_reflect_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) :
    (halves (reflect A hA)).length = (oddIdx A).length := by
  have hR := reflect_sorted hs hA
  have hndL := halves_nodup hR
  have hndO := oddIdx_nodup hs
  have hinj : ∀ a b, reflectHalf A hA a = reflectHalf A hA b → a = b := by
    intro a b h
    dsimp [reflectHalf] at h
    omega
  have hmapL : ((halves (reflect A hA)).map (reflectHalf A hA)).Nodup :=
    List.Pairwise.map _ (fun a b hne heq => hne (hinj a b heq)) hndL
  have hmapO : ((oddIdx A).map (reflectHalf A hA)).Nodup :=
    List.Pairwise.map _ (fun a b hne heq => hne (hinj a b heq)) hndO
  have hle1 : (halves (reflect A hA)).length ≤ (oddIdx A).length := by
    have := length_le_of_nodup_subset hmapL (fun y hy => by
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      exact (oddIdx_of_reflectHalf hs hA hhead hoddLast hx).1)
    simpa using this
  have hle2 : (oddIdx A).length ≤ (halves (reflect A hA)).length := by
    have := length_le_of_nodup_subset hmapO (fun x hx => by
      rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
      exact reflectHalf_mem hs hA hhead hoddLast hy)
    simpa using this
  omega

def sideConst (A : List Int) (hA : A ≠ []) : Int :=
  (A.getLast hA - 1) / 2 + A.getLast hA

theorem rawS1_to_reflect {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) {z : Int}
    (hz : z ∈ rawS1 A) :
    sideConst A hA - z ∈ rawS0 (reflect A hA) := by
  rcases mem_rawS1.1 hz with ⟨y, hy, b, hb, hne, rfl⟩
  have hx : reflectHalf A hA y ∈ halves (reflect A hA) :=
    reflectHalf_mem hs hA hhead hoddLast hy
  have hb' : A.getLast hA - b ∈ reflect A hA := by
    refine mem_reflect.2 ?_
    have : A.getLast hA - (A.getLast hA - b) = b := by omega
    simpa [this] using hb
  have hne' : A.getLast hA - b ≠ 2 * reflectHalf A hA y := by
    intro h
    rcases mem_oddIdx.1 hy with ⟨o, ho, hodd, hyeq⟩
    have hlast : (A.getLast hA - 1) / 2 * 2 = A.getLast hA - 1 :=
      Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
    have hy2 : y * 2 = o - 1 := by
      have : (o - 1) / 2 * 2 = o - 1 :=
        Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
      omega
    have hx2 : reflectHalf A hA y * 2 = A.getLast hA - o := by
      dsimp [reflectHalf]
      omega
    have hbO : b = o := by omega
    have hyO : 2 * y + 1 = o := by omega
    exact hne (hbO.trans hyO.symm)
  refine mem_rawS0.2 ⟨_, hx, _, hb', hne', ?_⟩
  dsimp [sideConst, reflectHalf]
  omega

theorem rawS0_reflect_to_S1 {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) {w : Int}
    (hw : w ∈ rawS0 (reflect A hA)) :
    sideConst A hA - w ∈ rawS1 A := by
  rcases mem_rawS0.1 hw with ⟨x, hx, b', hb', hne, rfl⟩
  have hback := oddIdx_of_reflectHalf hs hA hhead hoddLast hx
  let y := reflectHalf A hA x
  have hy : y ∈ oddIdx A := hback.1
  have hb : A.getLast hA - b' ∈ A := mem_reflect.1 hb'
  have hne' : A.getLast hA - b' ≠ 2 * y + 1 := by
    intro h
    have hx2 : x * 2 = A.getLast hA - (2 * y + 1) := by
      have hinv : reflectHalf A hA y = x := hback.2
      dsimp [reflectHalf] at hinv
      have hlast : (A.getLast hA - 1) / 2 * 2 = A.getLast hA - 1 :=
        Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
      have hy2 : y * 2 = 2 * y := by omega
      omega
    have : b' = 2 * x := by omega
    exact hne this
  refine mem_rawS1.2 ⟨y, hy, _, hb, hne', ?_⟩
  have hxinv : reflectHalf A hA y = x := hback.2
  dsimp [sideConst, reflectHalf, y] at hxinv ⊢
  omega

theorem rawS1_reflect_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) :
    (rawS1 A).eraseDups.length = (rawS0 (reflect A hA)).eraseDups.length := by
  let f : Int → Int := fun z => sideConst A hA - z
  have hinj : ∀ a b, f a = f b → a = b := by
    intro a b h
    dsimp [f] at h
    omega
  have hnd1 := nodup_eraseDups (rawS1 A)
  have hnd0 := nodup_eraseDups (rawS0 (reflect A hA))
  have hmap1 : ((rawS1 A).eraseDups.map f).Nodup :=
    List.Pairwise.map f (fun a b hne heq => hne (hinj a b heq)) hnd1
  have hmap0 : ((rawS0 (reflect A hA)).eraseDups.map f).Nodup :=
    List.Pairwise.map f (fun a b hne heq => hne (hinj a b heq)) hnd0
  have hle1 : (rawS1 A).eraseDups.length ≤ (rawS0 (reflect A hA)).eraseDups.length := by
    have := length_le_of_nodup_subset hmap1 (fun w hw => by
      rcases List.mem_map.1 hw with ⟨z, hz, rfl⟩
      exact List.mem_eraseDups.2
        (rawS1_to_reflect hs hA hhead hoddLast (List.mem_eraseDups.1 hz)))
    simpa using this
  have hle2 : (rawS0 (reflect A hA)).eraseDups.length ≤ (rawS1 A).eraseDups.length := by
    have := length_le_of_nodup_subset hmap0 (fun z hz => by
      rcases List.mem_map.1 hz with ⟨w, hw, rfl⟩
      exact List.mem_eraseDups.2
        (rawS0_reflect_to_S1 hs hA hhead hoddLast (List.mem_eraseDups.1 hw)))
    simpa using this
  omega

theorem odd_reflect_bound {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hoddLast : A.getLast hA % 2 = 1) :
    (oddIdx A).length + A.length ≤ (rawS1 A).eraseDups.length + 2 := by
  have hRne := reflect_ne A hA
  have hRsorted := reflect_sorted hs hA
  have hRhead : (reflect A hA).head hRne = 0 := reflect_head hs hA hhead
  have hRlast : (reflect A hA).getLast hRne = A.getLast hA :=
    reflect_last hs hA hhead
  have hRodd : (reflect A hA).getLast hRne % 2 = 1 := by omega
  have hnn : ∀ x ∈ reflect A hA, 0 ≤ x := fun x hx =>
    reflect_nonneg hs hA hhead hx
  have hbound := even_full_chain_bound hRsorted hRne hRhead hnn hRodd
  have hlen := halves_reflect_length hs hA hhead hoddLast
  have hside := rawS1_reflect_length hs hA hhead hoddLast
  have hRlen := reflect_length A hA
  omega

theorem progression_nodup {s : Int} (hspos : 0 < s) (k : Nat) :
    (progression 0 s k).Nodup :=
  nodup_of_sorted (by
    rw [progression_scale]
    exact scale_sorted hspos (interval_sorted k))

theorem rcard_of_step_progression {A : List Int} (hs : IsSet A) (_hA : A ≠ [])
    (_hhead : A.head _hA = 0) {s : Int} (hspos : 0 < s)
    (_hlast : A.getLast _hA = s * ((A.length : Int) - 1))
    (hshape : ∀ x ∈ A, ∃ j : Nat, j < A.length ∧ x = s * (j : Int))
    (hk : 4 ≤ A.length) :
    rcard A = 3 * A.length - 4 := by
  let k := A.length
  have hs0 : s ≠ 0 := by omega
  have hsubP : ∀ x ∈ A, x ∈ progression 0 s k := by
    intro x hx
    rcases hshape x hx with ⟨j, hj, rfl⟩
    simp [progression]
    exact ⟨j, hj, by simp⟩
  have hmemP : ∀ j : Nat, j < k → s * (j : Int) ∈ A := by
    intro j hj
    have hp : s * (j : Int) ∈ progression 0 s k := by
      simp [progression]
      exact ⟨j, hj, by simp⟩
    by_cases hmem : s * (j : Int) ∈ A
    · exact hmem
    · have hsubE : ∀ x ∈ A, x ∈ (progression 0 s k).erase (s * (j : Int)) := by
        intro x hx
        have hxP := hsubP x hx
        have hne : x ≠ s * (j : Int) := by
          intro heq
          exact hmem (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).2 hxP
      have hle := length_le_of_nodup_subset (nodup_of_sorted hs) hsubE
      have herase : ((progression 0 s k).erase (s * (j : Int))).length =
          (progression 0 s k).length - 1 :=
        List.length_erase_of_mem hp
      have hplen : (progression 0 s k).length = k := by simp [progression]
      have hkpos : 1 ≤ k := by omega
      omega
  have hiff : ∀ x, x ∈ rawSums A ↔ x ∈ rawSums (progression 0 s k) := by
    intro x
    constructor
    · intro hx
      rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, rfl⟩
      rcases hshape a ha with ⟨i, hi, rfl⟩
      rcases hshape b hb with ⟨j, hj, rfl⟩
      have hiP : s * (i : Int) ∈ progression 0 s k := by
        simp [progression]
        exact ⟨i, hi, by simp⟩
      have hjP : s * (j : Int) ∈ progression 0 s k := by
        simp [progression]
        exact ⟨j, hj, by simp⟩
      have hneP : s * (i : Int) ≠ s * (j : Int) := by
        intro h
        exact hne h
      exact mem_rawSums.2 ⟨_, hiP, _, hjP, hneP, rfl⟩
    · intro hx
      rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, rfl⟩
      have haA : a ∈ A := by
        simp [progression] at ha
        rcases ha with ⟨i, hi, rfl⟩
        simpa using hmemP i hi
      have hbA : b ∈ A := by
        simp [progression] at hb
        rcases hb with ⟨j, hj, rfl⟩
        simpa using hmemP j hj
      exact mem_rawSums.2 ⟨a, haA, b, hbA, hne, rfl⟩
  have hrc := rcard_eq_of_mem hiff
  have hp := rcard_progression (d := s) hs0 (k := k) hk
  omega

theorem reduced_bound {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0)
    (hred : ¬ (allEven A = true ∧ 2 ≤ A.length))
    (hk : 4 ≤ A.length) :
    3 * A.length ≤ rcard A + 4 := by
  have hnn : ∀ x ∈ A, 0 ≤ x := fun x hx =>
    nonneg_of_head_zero hs (fun _ => hhead) hx
  have hlong : 2 ≤ A.length := by omega
  have hodds : odds A ≠ [] := odds_ne_nil_of_reduced hred hlong
  have hpar : A.getLast hA % 2 = 0 ∨ A.getLast hA % 2 = 1 := by
    have := Int.emod_two_eq (A.getLast hA)
    omega
  cases hpar with
  | inl heven =>
    by_cases hsub : ∀ z ∈ rawS0 A, z ∈ evenChain A hA
    · rcases progression_of_even_chain hs hA hhead hnn heven (by omega) hsub with
        ⟨s, hspos, hlast, hshape⟩
      have := rcard_of_step_progression hs hA hhead hspos hlast hshape hk
      omega
    · have h0 := even_extra_chain_bound hs hA hhead hnn heven hlong hsub
      have h1 := odd_chain_bound hs hA hhead hnn hodds heven
      exact side_sums_bound h0 h1
  | inr hodd =>
    have h0 := even_full_chain_bound hs hA hhead hnn hodd
    have h1 := odd_reflect_bound hs hA hhead hodd
    exact side_sums_bound h0 h1

/-- Main theorem: a finite integer set with at least four elements has at least `3k-4` restricted dilate sums. -/
theorem restricted_dilate_bound {A : List Int} (hs : IsSet A) (hk : 4 ≤ A.length) :
    3 * A.length ≤ rcard A + 4 := by
  have hA : A ≠ [] := by
    intro h
    simp [h] at hk
  have hnorm := normalize_reduced hs hA
  let B := normalize A
  have hBne : B ≠ [] := by
    intro hB
    have : B.length = 0 := by simp [hB]
    have : A.length = 0 := by
      have : (normalize A).length = 0 := by simpa [B] using this
      rw [← normalize_length]
      exact this
    omega
  have hBhead : B.head hBne = 0 := hnorm.2.2.2.1
  have hBred := hnorm.2.2.2.2
  have hBlen : 4 ≤ B.length := by
    have hlenB : B.length = A.length := hnorm.2.1
    omega
  have hbound := reduced_bound hnorm.1 hBne hBhead hBred hBlen
  have hrc : rcard B = rcard A := hnorm.2.2.1
  have hlen : B.length = A.length := hnorm.2.1
  omega

/-- The same bound in subtracted form. -/
theorem restricted_dilate_bound_sub {A : List Int} (hs : IsSet A) (hk : 4 ≤ A.length) :
    3 * A.length - 4 ≤ rcard A := by
  have h := restricted_dilate_bound hs hk
  omega

/-- Sharpness: the interval `{0, ..., k-1}` attains `3k-4`. -/
theorem restricted_dilate_sharp {k : Nat} (hk : 4 ≤ k) :
    IsSet (interval k) ∧ (interval k).length = k ∧ rcard (interval k) = 3 * k - 4 := by
  refine ⟨?_, ?_, interval_rcard hk⟩
  · -- interval is strictly increasing
    exact interval_sorted k
  · simp [interval]

/-- The hypothesis `k ≥ 4` is necessary: `{0,1,2}` has only four restricted sums. -/
theorem restricted_dilate_k_three :
    IsSet ([0, 1, 2] : List Int) ∧ rcard [0, 1, 2] = 4 ∧
      ¬ (3 * ([0, 1, 2] : List Int).length ≤ rcard [0, 1, 2] + 4) := by
  refine ⟨?_, ?_, ?_⟩
  · change ([0, 1, 2] : List Int).Pairwise (· < ·)
    decide
  · decide
  · decide

/-- The constant `3k-4` is sharp: the length-four interval has eight restricted sums, not nine. -/
theorem restricted_dilate_constant_sharp :
    rcard (interval 4) = 8 ∧ ¬ (3 * 4 - 3 ≤ rcard (interval 4)) := by
  have h := interval_rcard (k := 4) (by decide)
  constructor
  · omega
  · omega

end RestrictedDilate
