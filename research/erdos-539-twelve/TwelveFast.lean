/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveActual
open Finset
namespace Erdos539Twelve

/-- Computational set of small nonnegative codes, with no dependent
Finset proof fields in the hot path. -/
theorem putKey_nodup (x : ℕ) (K : List ℕ) (hK : K.Nodup) :
    (putKey x K).Nodup := by
  unfold putKey
  split
  · exact hK
  · simp_all

theorem putKey_set (x : ℕ) (K : List ℕ) :
    (putKey x K).toFinset=insert x K.toFinset := by
  unfold putKey
  split
  · rename_i h
    exact (insert_eq_of_mem (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))).symm
  · simp

lemma foldList_set (d x : ℕ) (done K : List ℕ) :
    (done.foldl (fun acc y=>putKey (dkey d x y) (putKey (dkey d y x) acc)) K).toFinset =
    done.foldl (fun acc y=>insert (dkey d x y) (insert (dkey d y x) acc)) K.toFinset := by
  induction done generalizing K with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons,ih,putKey_set]

lemma plusList_set (d x : ℕ) (done K : List ℕ) :
    (plusList d x done K).toFinset=plusKeys d x done K.toFinset := by
  simp only [plusList,plusKeys,foldList_set,putKey_set]

lemma foldList_nodup (d x : ℕ) (done K : List ℕ) (hK : K.Nodup) :
    (done.foldl (fun acc y=>putKey (dkey d x y) (putKey (dkey d y x) acc)) K).Nodup := by
  induction done generalizing K with
  | nil => exact hK
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih _ (putKey_nodup _ _ (putKey_nodup _ _ hK))

lemma plusList_nodup (d x : ℕ) (done K : List ℕ) (hK : K.Nodup) :
    (plusList d x done K).Nodup :=
  foldList_nodup _ _ _ _ (putKey_nodup _ _ hK)

theorem budgetList_eq (K : List ℕ) (hK : K.Nodup) (bs : List ℕ) (p : ℕ) :
    budgetList K bs p=budgetOK K.toFinset bs p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have h0 := List.toFinset_card_of_nodup (hK.filter (fun x=>decide (digit p x=0)))
    have h1 := List.toFinset_card_of_nodup (hK.filter (fun x=>decide (digit p x≠0)))
    rw [List.toFinset_filter] at h0 h1
    simp only [decide_eq_true_eq] at h0 h1
    simp only [budgetList,budgetOK,ih, h0,h1]

lemma fibreList_eq (K R : List ℕ) (hK : K.Nodup) :
    fibreList K R=fibreOK K.toFinset R := by
  simp [fibreList,fibreOK,List.toFinset_card_of_nodup hK]

end Erdos539Twelve
