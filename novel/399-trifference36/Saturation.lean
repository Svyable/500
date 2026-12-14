-- One-word extensions of a union of full cosets, in any coordinate set.
namespace CosetSaturation
variable {I : Type}
abbrev W (I : Type) := I → Fin 3
def sub (v x : W I) : W I := fun i => v i - x i
def add (v x : W I) : W I := fun i => v i + x i
def sep (x y z : W I) : Prop :=
  ∃ i, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i
def valid (B : W I → Prop) : Prop :=
  ∀ x y z, B x → B y → B z → x ≠ y → y ≠ z → x ≠ z → sep x y z
theorem sep.left {x y z : W I} (h : sep x y z) : sep y x z := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,Ne.symm a,c,b⟩
theorem sep.right {x y z : W I} (h : sep x y z) : sep x z y := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,c,Ne.symm b,a⟩
private theorem inject {x y : W I} (t : W I) (h : x ≠ y) :
    sub t x ≠ sub t y := by
  intro e
  apply h
  funext i
  exact (show ∀ a b c : Fin 3, a-b = a-c → b=c by decide)
    (t i) (x i) (y i) (congrFun e i)
private theorem reflect (t x y z : W I)
    (h : sep (sub t x) (sub t y) (sub t z)) : sep x y z := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,fun e => a (congrArg (fun w => t i - w) e),
    fun e => b (congrArg (fun w => t i - w) e),
    fun e => c (congrArg (fun w => t i - w) e)⟩

theorem saturate (H B : W I → Prop) (v : W I)
    (direction : valid H) (base : valid B)
    (stable : ∀ t x, H t → B x → B (add t x))
    (candidate : ∀ x y, B x → B y → x ≠ y → sep x y v) :
    valid (fun w => B w ∨ H (sub v w)) := by
  have one : ∀ x y z, B x → B y → H (sub v z) → x ≠ y → sep x y z := by
    intro x y z hx hy hz xy
    let t := sub v z
    have ne : add t x ≠ add t y := by
      intro e
      apply xy
      funext i
      exact (show ∀ a b c : Fin 3, a+b=a+c → b=c by decide)
        (t i) (x i) (y i) (congrFun e i)
    have h := candidate _ _ (stable t x hz hx) (stable t y hz hy) ne
    have eq : add t z = v := by
      funext i
      exact (show ∀ a b : Fin 3, a-b+b=a by decide) (v i) (z i)
    rw [← eq] at h
    obtain ⟨i,a,b,c⟩ := h
    exact ⟨i,fun e => a (congrArg (fun w => t i + w) e),
      fun e => b (congrArg (fun w => t i + w) e),
      fun e => c (congrArg (fun w => t i + w) e)⟩
  have two : ∀ x y z, H (sub v x) → H (sub v y) → B z → x ≠ y → sep x y z := by
    intro x y z hx hy hz xy
    let t := add v z
    have land (w : W I) (hw : H (sub v w)) : B (sub t w) := by
      have eq : add (sub v w) z = sub t w := by
        funext i
        exact (show ∀ a b c : Fin 3, a-b+c=a+c-b by decide) (v i) (w i) (z i)
      exact eq ▸ stable _ _ hw hz
    apply reflect t
    rw [show sub t z = v by
          funext i
          exact (show ∀ a b : Fin 3, a+b-b=a by decide) (v i) (z i)]
    exact candidate _ _ (land x hx) (land y hy) (inject t xy)
  intro x y z hx hy hz xy yz xz
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact base _ _ _ hx hy hz xy yz xz
  · exact one _ _ _ hx hy hz xy
  · exact (one _ _ _ hx hz hy xz).right
  · exact (two _ _ _ hy hz hx yz).right.left
  · exact (one _ _ _ hy hz hx yz).right.left
  · exact (two _ _ _ hx hz hy xz).right
  · exact two _ _ _ hx hy hz xy
  · exact reflect v x y z (direction _ _ _ hx hy hz (inject v xy) (inject v yz) (inject v xz))
#print axioms saturate
end CosetSaturation
