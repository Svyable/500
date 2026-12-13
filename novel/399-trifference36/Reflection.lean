-- Coordinatewise proof, independent of the finite search and of Mathlib.
namespace ParallelBlock
abbrev Word := Fin 11 → Fin 3
def rainbow (x y z : Word) : Prop :=
  ∃ i, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i
def shift (x y : Word) : Word := fun i => x i + y i
def mirror (v x : Word) : Word := fun i => v i - x i
def code (B : Word → Prop) : Prop :=
  ∀ x y z, B x → B y → B z → x ≠ y → y ≠ z → x ≠ z → rainbow x y z

private theorem sub_inj : ∀ a b c : Fin 3, a - b = a - c → b = c := by decide
private theorem add_inj : ∀ a b c : Fin 3, a + b = a + c → b = c := by decide
private theorem cancel : ∀ a b : Fin 3, a + (b-a) = b := by decide
private theorem twice : ∀ a b : Fin 3, a - (a-b) = b := by decide

theorem rainbow.swap12 {x y z} (h : rainbow x y z) : rainbow y x z := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,Ne.symm a,c,b⟩
theorem rainbow.swap23 {x y z} (h : rainbow x y z) : rainbow x z y := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,c,Ne.symm b,a⟩

-- A candidate compatible with one additive subgroup automatically gives
-- a full second parallel block. No claim of compatibility with other additions.
theorem completeParallel (B : Word → Prop) (v : Word)
    (closed : ∀ a b, B a → B b → B (mirror a b))
    (base : code B)
    (candidate : ∀ x y, B x → B y → x ≠ y → rainbow x y v) :
    code (fun w => B w ∨ B (mirror v w)) := by
  have mixed : ∀ x y z, B x → B y → B (mirror v z) → x ≠ y → rainbow x y z := by
    intro x y z hx hy hz hxy
    let t := mirror v z
    have move : ∀ a, B a → B (shift t a) := by
      intro a ha
      have neg := closed (mirror a a) a (closed a a ha ha) ha
      have eq : mirror t (mirror (mirror a a) a) = shift t a := by
        funext i
        exact (show ∀ m n : Fin 3, m - ((n-n)-n) = m+n by decide) (t i) (a i)
      exact eq ▸ closed t _ hz neg
    have ne : shift t x ≠ shift t y := by
      intro e
      exact hxy (funext fun i => add_inj _ _ _ (congrFun e i))
    have vz : shift t z = v := by
      funext i
      exact (show ∀ a b : Fin 3, (b-a)+a = b by decide) (z i) (v i)
    have h := candidate _ _ (move x hx) (move y hy) ne
    rw [← vz] at h
    obtain ⟨i,a,b,c⟩ := h
    exact ⟨i,fun e => a (congrArg (fun u => t i + u) e),
      fun e => b (congrArg (fun u => t i + u) e),
      fun e => c (congrArg (fun u => t i + u) e)⟩
  have back : ∀ x y z, rainbow (mirror v x) (mirror v y) (mirror v z) → rainbow x y z := by
    intro x y z h
    obtain ⟨i,a,b,c⟩ := h
    exact ⟨i,fun e => a (congrArg (fun u => v i - u) e),
      fun e => b (congrArg (fun u => v i - u) e),
      fun e => c (congrArg (fun u => v i - u) e)⟩
  have inj : ∀ {a b}, a ≠ b → mirror v a ≠ mirror v b :=
    fun h e => h (funext fun i => sub_inj _ _ _ (congrFun e i))
  have inv : ∀ a, B a → B (mirror v (mirror v a)) := by
    intro a ha
    rwa [show mirror v (mirror v a) = a from funext fun i => twice (v i) (a i)]
  intro x y z hx hy hz xy yz xz
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact base x y z hx hy hz xy yz xz
  · exact mixed x y z hx hy hz xy
  · exact (mixed x z y hx hz hy xz).swap23
  · exact back x y z (mixed _ _ _ hy hz (inv x hx) (inj yz)).swap23.swap12
  · exact (mixed y z x hy hz hx yz).swap23.swap12
  · exact back x y z (mixed _ _ _ hx hz (inv y hy) (inj xz)).swap23
  · exact back x y z (mixed _ _ _ hx hy (inv z hz) (inj xy))
  · exact back x y z (base _ _ _ hx hy hz (inj xy) (inj yz) (inj xz))
#print axioms completeParallel
end ParallelBlock
