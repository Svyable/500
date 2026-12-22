import RootedGraph

namespace CutTwins.Graph.Painted
open CutTwins
open CutTwins.Graph
set_option maxHeartbeats 6000000

private theorem idxOf_bound [DecidableEq α] {x : α} {L : List α} (h : x ∈ L) :
    L.idxOf x < L.length := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    by_cases e : a = x
    · subst a; simp
    · have h' : x ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have hr := ih h'
      rw [List.idxOf_cons]
      have q : (a == x) = false := by simp [e]
      rw [q]
      change List.idxOf x L + 1 < L.length + 1
      omega

private theorem idxOf_get [DecidableEq α] {L : List α} (n : L.Nodup)
    (i : Nat) (h : i < L.length) : L.idxOf L[i] = i := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    cases i with
    | zero => exact List.idxOf_cons_self
    | succ i =>
      rw [List.getElem_cons_succ]
      have r : i < L.length := by simp at h; omega
      have q : (a == L[i]) = false := by
        have e : a ≠ L[i] := by
          intro e
          exact (List.nodup_cons.mp n).1 (e.symm ▸ List.getElem_mem r)
        simp [e]
      rw [List.idxOf_cons,q]
      change List.idxOf L[i] L + 1 = i+1
      rw [ih (List.nodup_cons.mp n).2]

theorem componentRoots_nodup (m : Mask t) : (componentRoots m).Nodup :=
  List.Nodup.sublist List.filter_sublist (addresses_nodup t)

/-- Canonical palette labels each component by the position of its root. -/
noncomputable def canonicalColour (m : Mask t) (x : V t) : Nat := by
  letI : DecidableEq (V t) := fun x y => Classical.propDecidable (x=y)
  exact (componentRoots m).idxOf (representative m x)

theorem canonical_range (m : Mask t) (x : V t) : canonicalColour m x ≤ cutCount m := by
  letI : DecidableEq (V t) := fun x y => Classical.propDecidable (x=y)
  have h := idxOf_bound ((mem_componentRoots _ _).mpr (representative_is_component_root m x))
  change canonicalColour m x < (componentRoots m).length at h
  rw [componentRoots_length,component_count] at h
  omega

theorem canonical_surj (m : Mask t) (c : Nat) (h : c ≤ cutCount m) :
    ∃ x, canonicalColour m x = c := by
  letI : DecidableEq (V t) := fun x y => Classical.propDecidable (x=y)
  have r : c < (componentRoots m).length := by
    rw [componentRoots_length,component_count]; omega
  let x := (componentRoots m)[c]
  have hx : x ∈ componentRoots m := List.getElem_mem r
  refine ⟨x,?_⟩
  unfold canonicalColour
  rw [(representative_fixed _ _).mpr ((mem_componentRoots _ _).mp hx)]
  exact idxOf_get (componentRoots_nodup m) c r

/-- Size vector of the actual ordinary components, indexed by canonical roots. -/
def componentSize (m : Mask t) (x : V t) : Nat :=
  (addresses t).countP (fun y => rank (representative m y) == rank x)

def sizeProfile (m : Mask t) : List Nat := (componentRoots m).map (componentSize m)

theorem sizeProfile_of_palette (p : Painted t) (h : Valid (cuts p) p)
    (surj : ∀ c ≤ cuts p, ∃ x, colour p x = c) :
    (sizeProfile (mask p)).Perm ((List.range (cuts p+1)).map (fun c => p.colourWord.count c)) := by
  have em : ∀ x ∈ componentRoots (mask p), componentSize (mask p) x = p.colourWord.count (colour p x) := by
    intro x hx
    have e := colour_exponent_eq_component_size p h surj x
    rw [(representative_fixed _ _).mpr ((mem_componentRoots _ _).mp hx)] at e
    exact e.symm
  unfold sizeProfile
  rw [List.map_congr_left em]
  simpa only [List.map_map,Function.comp_def] using (roots_colours_perm p h surj).map (fun c => p.colourWord.count c)

theorem root_paint_valid (m : Mask t) :
    Valid (cutCount m) (fromGraph m (canonicalColour m)) := by
  apply (valid_iff _ _).mpr
  simp only [fromGraph_colour,fromGraph_mask]
  exact ⟨canonical_range m, fun x => by
    unfold canonicalColour
    rw [← representative_of_reach (reach_representative m x)]⟩

theorem cuts_fromGraph (m : Mask t) (f : V t → Nat) :
    cuts (fromGraph m f) = cutCount m := by rw [cuts_eq_count,fromGraph_mask]

private theorem profile_transfer {t u : Tree} (m : Mask t)
    (h : ∀ sample, histogramCoeff t (cutCount m) (cutCount m) sample =
      histogramCoeff u (cutCount m) (cutCount m) sample) :
    ∃ z : Mask u, cutCount z = cutCount m ∧ (sizeProfile m).Perm (sizeProfile z) := by
  let k := cutCount m
  let p := fromGraph m (canonicalColour m)
  have hp : cuts p = k := cuts_fromGraph m _
  have vm : Valid k p := root_paint_valid m
  have sp : ∀ c ≤ k, ∃ x, colour p x = c := by simpa [p] using canonical_surj m
  have pos : 0 < histogramCoeff t k k p.colourWord :=
    List.countP_pos_iff.mpr ⟨p,(mem_ordinaryPaints p k k).mpr ⟨vm,hp⟩,by simp⟩
  rw [h p.colourWord] at pos
  obtain ⟨q,hq,pq⟩ := List.countP_pos_iff.mp pos
  have qp : q.colourWord.Perm p.colourWord := of_decide_eq_true pq
  have ⟨vq,cq⟩ := (mem_ordinaryPaints q k k).mp hq
  have sq : ∀ c ≤ k, ∃ x, colour q x = c := by
    intro c hc
    obtain ⟨x,ex⟩ := sp c hc
    have e : c ∈ p.colourWord := List.mem_map.mpr ⟨x,mem_addresses x,ex⟩
    obtain ⟨y,_,ey⟩ := List.mem_map.mp (qp.mem_iff.mpr e)
    exact ⟨y,ey⟩
  refine ⟨mask q,by rw [← cuts_eq_count,cq],?_⟩
  have a := sizeProfile_of_palette p (hp.symm ▸ vm) (hp.symm ▸ sp)
  have b := sizeProfile_of_palette q (cq.symm ▸ vq) (cq.symm ▸ sq)
  rw [hp] at a
  rw [cq] at b
  have e : (List.range (k+1)).map (fun c => p.colourWord.count c) =
    (List.range (k+1)).map (fun c => q.colourWord.count c) := by
    exact congrArg (fun f => (List.range (k+1)).map f)
      (funext fun c => ((List.perm_iff_count.mp qp) c).symm)
  rw [e] at a
  simpa [p] using a.trans b.symm

/-- Ordinary uncoloured partition support is identical. This is not yet
multiplicity equality. -/
theorem sizeProfile_support_of_near {X Y : Tree} {r : Nat} (sz : size X = size Y) (agree : ∀ m w, Near r (score m w X) (score m w Y)) (k : Nat) (h : k < r) (parts : List Nat) :
    (∃ m : Mask X, cutCount m = k ∧ (sizeProfile m).Perm parts) ↔
    (∃ m : Mask Y, cutCount m = k ∧ (sizeProfile m).Perm parts) := by
  constructor
  · rintro ⟨m,hm,hp⟩
    obtain ⟨z,hz,e⟩ := profile_transfer (u := Y) m (by simpa [hm] using histogramCoeff_of_near sz agree k k · h)
    exact ⟨z,hz.trans hm,e.symm.trans hp⟩
  · rintro ⟨m,hm,hp⟩
    obtain ⟨z,hz,e⟩ := profile_transfer (u := X) m
      (by intro sample; simpa [hm] using (histogramCoeff_of_near sz agree k k sample h).symm)
    exact ⟨z,hz.trans hm,e.symm.trans hp⟩

theorem sizeProfile_support_twins (n k : Nat) (h : k < depth n) (parts : List Nat) :
    (∃ m : Mask (twins n).1, cutCount m = k ∧ (sizeProfile m).Perm parts) ↔
    (∃ m : Mask (twins n).2, cutCount m = k ∧ (sizeProfile m).Perm parts) := by
  exact sizeProfile_support_of_near (Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm))
    (fun _ _ => sharpNear n) k h parts

/-- At the concrete counterexample candidate size, ordinary nonisomorphism
and uncoloured support equality are unconditional. Multiplicity equality is
not included in this theorem. -/
theorem witness30_support :
    size (twins 5).1 = 8191 ∧ size (twins 5).2 = 8191 ∧
    ¬ Nonempty (UnrootedIso (twins 5).1 (twins 5).2) ∧
    ∀ k ≤ 30, ∀ parts,
      (∃ m : Mask (twins 5).1, cutCount m = k ∧ (sizeProfile m).Perm parts) ↔
      (∃ m : Mask (twins 5).2, cutCount m = k ∧ (sizeProfile m).Perm parts) := by
  refine ⟨?_, ?_, twins_unrooted_noniso 5, ?_⟩
  · have h := (twinsSize 5).1
    change _ + 1 = 8192 at h
    omega
  · have h := (twinsSize 5).2
    change _ + 1 = 8192 at h
    omega
  · intro k h parts
    exact sizeProfile_support_twins 5 k (by change k < 63; omega) parts

#print axioms witness30_support
#print axioms sizeProfile_support_twins
end CutTwins.Graph.Painted
