import Anchor
namespace ParallelBlock

-- The nine possible simultaneous translations.
def offsets : List Word :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).map (row a)

theorem inOffsets (w : Word) (hw : anchor w) : w ∈ offsets := by
  obtain ⟨a,b,rfl⟩ := hw
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,
    List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩

private theorem cancelRight {a b h : Word} (e : mirror a h = mirror b h) :
    a = b := by
  funext i
  exact (show ∀ x y z : Fin 3, x-z = y-z → x=y by decide)
    (a i) (b i) (h i) (congrFun e i)

private theorem cancelLeft {a b h : Word} (e : mirror h a = mirror h b) :
    a = b := by
  funext i
  exact (show ∀ x y z : Fin 3, z-x = z-y → x=y by decide)
    (a i) (b i) (h i) (congrFun e i)

private theorem distinctOffsets (x : Word) (l : List Word) (d : l.Nodup) :
    (l.map (mirror x)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp d
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl⟩
    intro hm
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hm
    exact ha (cancelLeft e ▸ hb)

-- List of distinct occupied words from the coset containing x.
def slice (S : Word → Prop) (x : Word) (l : List Word) : Prop :=
  l.Nodup ∧ ∀ u ∈ l, S u ∧ anchor (mirror x u)

private theorem land {S : Word → Prop} {x : Word} {l : List Word}
    (h : slice S x l) : l.map (mirror x) ⊆ offsets := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact inOffsets _ (h.2 u hu).2

private theorem undo (x y : Word) : mirror x (mirror x y) = y := by
  funext i
  exact (show ∀ a b : Fin 3, a-(a-b)=b by decide) (x i) (y i)

-- If the two slice sizes sum to more than nine, *all* choices x and y
-- from their respective cosets separate against every anchor word.
theorem crossFill {S : Word → Prop} (valid : code S)
    (full : ∀ w, anchor w → S w) {x y z : Word}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hz : anchor z)
    {A B : List Word} (ha : slice S x A) (hb : slice S y B)
    (large : 9 < A.length + B.length) : rainbow x y z := by
  have common : ∃ t, t ∈ A.map (mirror x) ∧ t ∈ B.map (mirror y) := by
    apply Classical.byContradiction
    intro no
    have nd : (A.map (mirror x) ++ B.map (mirror y)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨distinctOffsets _ _ ha.1,distinctOffsets _ _ hb.1,?_⟩
      intro a h b k e
      exact no ⟨b,e ▸ h,k⟩
    have sub : A.map (mirror x) ++ B.map (mirror y) ⊆ offsets := by
      intro a h
      exact (List.mem_append.mp h).elim (fun u => land ha u) (fun u => land hb u)
    have le := nd.length_le_of_subset sub
    rw [List.length_append,List.length_map,List.length_map,
      show offsets.length = 9 by decide] at le
    exact Nat.not_lt_of_ge le large
  obtain ⟨t,ht,kt⟩ := common
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp ht
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp kt
  have ht' : anchor t := eu ▸ (ha.2 u hu).2
  have sx : S (mirror x t) := by rw [← eu,undo]; exact (ha.2 u hu).1
  have sy : S (mirror y t) := by rw [← ev,undo]; exact (hb.2 v hv).1
  obtain ⟨i,a,b,c⟩ := valid _ _ _ sx sy (full _ (anchorClosed z t hz ht'))
    (fun e => xy (cancelRight e)) (fun e => yz (cancelRight e))
    (fun e => xz (cancelRight e))
  exact ⟨i,fun e => a (congrArg (fun w => w - t i) e),
    fun e => b (congrArg (fun w => w - t i) e),
    fun e => c (congrArg (fun w => w - t i) e)⟩
#print axioms crossFill
end ParallelBlock
