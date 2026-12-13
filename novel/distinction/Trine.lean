import Init
set_option autoImplicit false
namespace Distinction.Trine

-- One classical bit. Each message uses a private randomized encoder.
-- p a is the chance of sending 0. Each decoder row may abstain.
def row (f : Fin 3 → Rat) :=
  0 ≤ f 0 ∧ 0 ≤ f 1 ∧ 0 ≤ f 2 ∧ f 0 + f 1 + f 2 ≤ 1

def succeeds (p f g : Fin 3 → Rat) (a : Fin 3) :=
  p a * f a + (1-p a)*g a

private theorem choose_row (p f g : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (e : 1/2 < p*f + (1-p)*g) : 1/2 < f ∨ 1/2 < g := by
  by_cases a : f ≤ 1/2
  · by_cases b : g ≤ 1/2
    · have u := Rat.mul_le_mul_of_nonneg_left a lo
      have v := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ 1-p by grind)
      grind
    · grind
  · grind

theorem classical_limit (p f g : Fin 3 → Rat) (prob : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hf : row f) (hg : row g) : ∃ a, succeeds p f g a ≤ 1/2 := by
  apply Classical.byContradiction
  intro no
  have h (a) : 1/2 < f a ∨ 1/2 < g a := by
    apply choose_row (p a) _ _ (prob a).1 (prob a).2
    have e : ¬ succeeds p f g a ≤ 1/2 := fun t => no ⟨a,t⟩
    unfold succeeds at e
    grind
  have x := h 0
  have y := h 1
  have z := h 2
  unfold row at hf hg
  grind

def left : Fin 3 → Rat := fun i => if i = 2 then 0 else 1/2
def right : Fin 3 → Rat := fun i => if i = 2 then 1 else 0
def encode : Fin 3 → Rat := fun i => if i = 2 then 0 else 1

theorem classical_tight :
    row left ∧ row right ∧ ∀ a, (0 ≤ encode a ∧ encode a ≤ 1) ∧
    1/2 ≤ succeeds encode left right a := by
  refine ⟨by unfold row; decide +kernel,by unfold row; decide +kernel,?_⟩
  intro a
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

-- Real two-dimensional plane in coordinates (x,sqrt(3)y).
abbrev Plane := Rat × Rat
def dot (x y : Plane) := x.1*y.1 + 3*x.2*y.2
def ray (a : Fin 3) : Plane :=
  if a = 0 then (1,0) else if a = 1 then (-(1/2),1/2) else (-(1/2),-(1/2))
def outcome (a : Fin 3) (x : Plane) := (2/3)*dot (ray a) x * dot (ray a) x

theorem positive (a : Fin 3) (x : Plane) : 0 ≤ outcome a x := by
  let t := dot (ray a) x
  have sq : 0 ≤ t*t := by
    by_cases e : 0 ≤ t
    · exact Rat.mul_nonneg e e
    · have u : 0 ≤ -t := by grind
      have := Rat.mul_nonneg u u
      grind
  exact (show 0 ≤ (2/3:Rat)*t*t by rw [Rat.mul_assoc]; exact Rat.mul_nonneg (by decide +kernel) sq)

theorem complete (x : Plane) :
    outcome 0 x + outcome 1 x + outcome 2 x = dot x x := by
  have a : ray 0 = (1,0) := by decide +kernel
  have b : ray 1 = (-(1/2),1/2) := by decide +kernel
  have c : ray 2 = (-(1/2),-(1/2)) := by decide +kernel
  simp only [outcome,a,b,c,dot]
  grind

theorem quantum_tight (a : Fin 3) :
    dot (ray a) (ray a) = 1 ∧ outcome a (ray a) = 2/3 := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

-- General positive effects evaluated on the two unit axes and the input.
-- The input and perpendicular form another orthonormal pair, so its
-- probability is at most the two diagonal entries combined.
theorem trace_ceiling (success dx dy : Fin 3 → Rat)
    (x : dx 0 + dx 1 + dx 2 ≤ 1) (y : dy 0 + dy 1 + dy 2 ≤ 1)
    (bounded : ∀ a, success a ≤ dx a + dy a) : ∃ a, success a ≤ 2/3 := by
  have a := bounded 0
  have b := bounded 1
  have c := bounded 2
  by_cases u : success 0 ≤ 2/3
  · exact ⟨0,u⟩
  by_cases v : success 1 ≤ 2/3
  · exact ⟨1,v⟩
  exact ⟨2,by grind⟩
end Distinction.Trine

namespace Distinction.Trine

-- Shared random trit r suppresses label r. The other two labels get
-- distinct codes. This is side information at the receiver.
def send (r a : Fin 3) : Bool := if r = 0 then decide (a = 1) else decide (a = 0)
def read (r : Fin 3) (bit : Bool) : Fin 3 :=
  if bit then (if r = 0 then 1 else 0) else (if r = 2 then 1 else 2)

theorem shared_coin (a : Fin 3) :
    (if read 0 (send 0 a) = a then 1 else 0) +
    (if read 1 (send 1 a) = a then 1 else 0) +
    (if read 2 (send 2 a) = a then 1 else 0) = 2 := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> decide

-- Quadratic effects in the weighted basis, with y-axis entry c.
def form (a b c : Rat) (x : Plane) := a*x.1*x.1 + b*x.1*x.2 + 3*c*x.2*x.2

theorem form_bound (a b c : Rat) (pos : ∀ y, 0 ≤ form a b c y)
    (x : Plane) (unit : dot x x = 1) : form a b c x ≤ a+c := by
  have e := pos (-3*x.2,x.1)
  have u := congrArg (fun z => (3*a+3*c)*z) unit
  simp only [dot,form] at e u ⊢
  have eq : 3*form a b c x + form a b c (-3*x.2,x.1) = 3*(a+c) := by
    simp only [form]
    grind
  simp only [form] at eq
  grind

theorem quadratic_limit (a b c : Fin 3 → Rat) (x : Fin 3 → Plane)
    (unit : ∀ i, dot (x i) (x i) = 1)
    (pos : ∀ i y, 0 ≤ form (a i) (b i) (c i) y)
    (cap : ∀ y, form (a 0) (b 0) (c 0) y + form (a 1) (b 1) (c 1) y +
      form (a 2) (b 2) (c 2) y ≤ dot y y) :
    ∃ i, form (a i) (b i) (c i) (x i) ≤ 2/3 := by
  have p := cap (1,0)
  have q := cap (0,1)
  simp only [dot,form] at p q
  exact trace_ceiling _ a c (by grind) (by grind) (fun i => form_bound _ _ _ (pos i) _ (unit i))
end Distinction.Trine
