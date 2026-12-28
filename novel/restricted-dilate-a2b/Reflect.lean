import Main

/-!
Reflection `x ↦ max - x` swaps the even and odd restricted sides.
-/

namespace RestrictedDilate

def reflect (A : List Int) (hA : A ≠ []) : List Int :=
  (A.map fun x => A.getLast hA - x).reverse

theorem mem_reflect {A : List Int} {hA : A ≠ []} {x : Int} :
    x ∈ reflect A hA ↔ A.getLast hA - x ∈ A := by
  constructor
  · intro hx
    have hx' : x ∈ A.map fun y => A.getLast hA - y := by
      simpa [reflect] using hx
    rcases List.mem_map.1 hx' with ⟨y, hy, rfl⟩
    have : A.getLast hA - (A.getLast hA - y) = y := by omega
    simpa [this] using hy
  · intro hx
    have hmap : x ∈ A.map fun y => A.getLast hA - y :=
      List.mem_map.2 ⟨A.getLast hA - x, hx, by omega⟩
    simpa [reflect] using hmap

theorem reflect_sorted {A : List Int} (hs : IsSet A) (hA : A ≠ []) :
    IsSet (reflect A hA) := by
  have hpair : (A.map fun x => A.getLast hA - x).Pairwise (· > ·) :=
    List.Pairwise.map (fun x => A.getLast hA - x)
      (fun a b hlt => by
        have : A.getLast hA - b < A.getLast hA - a := by omega
        exact this) hs
  have hrev : ((A.map fun x => A.getLast hA - x).reverse).Pairwise (· < ·) :=
    List.pairwise_reverse.2 (hpair.imp fun h => h)
  simpa [reflect, IsSet] using hrev

theorem reflect_length (A : List Int) (hA : A ≠ []) :
    (reflect A hA).length = A.length := by
  simp [reflect]

theorem reflect_ne (A : List Int) (hA : A ≠ []) : reflect A hA ≠ [] := by
  intro h
  have : (reflect A hA).length = 0 := by simp [h]
  have : A.length = 0 := by simpa [reflect_length] using this
  exact hA (List.eq_nil_of_length_eq_zero this)

theorem reflect_head {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (_hhead : A.head hA = 0) :
    (reflect A hA).head (reflect_ne A hA) = 0 := by
  have hlast : A.getLast hA ∈ A := List.getLast_mem hA
  have hmem : (0 : Int) ∈ reflect A hA := by
    refine mem_reflect.2 ?_
    simp
  have hle := head_le_of_sorted (reflect_sorted hs hA) (reflect_ne A hA) hmem
  have hnn : 0 ≤ (reflect A hA).head (reflect_ne A hA) := by
    have hmemHead := head_mem (reflect_ne A hA)
    have hpre := (mem_reflect.1 hmemHead)
    have hleLast := le_getLast_of_sorted hs hA hpre
    omega
  omega

theorem reflect_last {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) :
    (reflect A hA).getLast (reflect_ne A hA) = A.getLast hA := by
  have h0 : (0 : Int) ∈ A := zero_mem_of_head hA hhead
  have hmem : A.getLast hA ∈ reflect A hA := by
    refine mem_reflect.2 ?_
    simpa using h0
  have hle := le_getLast_of_sorted (reflect_sorted hs hA) (reflect_ne A hA) hmem
  have hlastMem := List.getLast_mem (reflect_ne A hA)
  have hpre := mem_reflect.1 hlastMem
  have hge : 0 ≤ A.getLast hA - (reflect A hA).getLast (reflect_ne A hA) := by
    have := head_le_of_sorted hs hA hpre
    omega
  have hlastLe : (reflect A hA).getLast (reflect_ne A hA) ≤ A.getLast hA := by omega
  omega

theorem raw_reflect {A : List Int} (_hs : IsSet A) (hA : A ≠ []) {x : Int}
    (hx : x ∈ rawSums A) :
    3 * A.getLast hA - x ∈ rawSums (reflect A hA) := by
  rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, rfl⟩
  have ha' : A.getLast hA - a ∈ reflect A hA := by
    refine mem_reflect.2 ?_
    have : A.getLast hA - (A.getLast hA - a) = a := by omega
    simpa [this] using ha
  have hb' : A.getLast hA - b ∈ reflect A hA := by
    refine mem_reflect.2 ?_
    have : A.getLast hA - (A.getLast hA - b) = b := by omega
    simpa [this] using hb
  have hne' : A.getLast hA - a ≠ A.getLast hA - b := by
    intro h
    exact hne (by omega)
  have hsum :
      (A.getLast hA - a) + 2 * (A.getLast hA - b) =
        3 * A.getLast hA - (a + 2 * b) := by omega
  simpa [hsum] using raw_of_pair ha' hb' hne'

theorem rcard_reflect {A : List Int} (hs : IsSet A) (hA : A ≠ []) :
    rcard (reflect A hA) = rcard A := by
  let f : Int → Int := fun x => 3 * A.getLast hA - x
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y h
    dsimp [f] at h
    omega
  have hto : ∀ x ∈ rlist A, f x ∈ rlist (reflect A hA) := by
    intro x hx
    exact mem_rlist.2 (raw_reflect hs hA (mem_rlist.1 hx))
  have hfrom : ∀ x ∈ rlist (reflect A hA), f x ∈ rlist A := by
    intro x hx
    have hxraw : x ∈ rawSums (reflect A hA) := mem_rlist.1 hx
    rcases mem_rawSums.1 hxraw with ⟨a, ha, b, hb, hne, rfl⟩
    have haA : A.getLast hA - a ∈ A := mem_reflect.1 ha
    have hbA : A.getLast hA - b ∈ A := mem_reflect.1 hb
    have hneA : A.getLast hA - a ≠ A.getLast hA - b := by
      intro h
      exact hne (by omega)
    have hsum :
        (A.getLast hA - a) + 2 * (A.getLast hA - b) =
          3 * A.getLast hA - (a + 2 * b) := by omega
    have : f (a + 2 * b) ∈ rawSums A :=
      mem_rawSums.2 ⟨_, haA, _, hbA, hneA, hsum.symm⟩
    exact mem_rlist.2 this
  have hndA := rlist_nodup A
  have hndR := rlist_nodup (reflect A hA)
  have hmapA : ((rlist A).map f).Nodup :=
    List.Pairwise.map f (fun a b hne heq => hne (hinj a b heq)) hndA
  have hmapR : ((rlist (reflect A hA)).map f).Nodup :=
    List.Pairwise.map f (fun a b hne heq => hne (hinj a b heq)) hndR
  have hle1 : rcard A ≤ rcard (reflect A hA) := by
    have := length_le_of_nodup_subset hmapA (fun x hx => by
      rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
      exact hto y hy)
    simpa [rcard] using this
  have hle2 : rcard (reflect A hA) ≤ rcard A := by
    have := length_le_of_nodup_subset hmapR (fun x hx => by
      rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
      exact hfrom y hy)
    simpa [rcard] using this
  omega

end RestrictedDilate
