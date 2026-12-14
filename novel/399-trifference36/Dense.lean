import Saturation
namespace CosetSaturation
variable {I : Type}

private theorem avoid (l : List (W I)) (p q r : W I → Bool)
    (h : (l.filter p).length + (l.filter q).length + (l.filter r).length < l.length) :
    ∃ t ∈ l, p t = false ∧ q t = false ∧ r t = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : p a = false ∧ q a = false ∧ r a = false
    · exact ⟨a,by simp,e⟩
    have lt : (l.filter p).length + (l.filter q).length + (l.filter r).length < l.length := by
      cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
        simp [hp,hq,hr] at e h <;> omega
    obtain ⟨t,ht,ok⟩ := ih lt
    exact ⟨t,List.mem_cons_of_mem _ ht,ok⟩

def loss (l : List (W I)) (S : W I → Bool) (x : W I) : Nat :=
  (l.filter (fun t => !(S (sub x t)))).length

private theorem cancelR {x y : W I} (t : W I) (h : x ≠ y) : sub x t ≠ sub y t := by
  intro e
  apply h
  funext i
  exact (show ∀ a b c : Fin 3, a-c=b-c → a=b by decide)
    (x i) (y i) (t i) (congrFun e i)

private theorem cancelL {x y : W I} (t : W I) (h : x ≠ y) : sub t x ≠ sub t y := by
  intro e
  apply h
  funext i
  exact (show ∀ a b c : Fin 3, c-a=c-b → a=b by decide)
    (x i) (y i) (t i) (congrFun e i)

theorem denseCompletion (H B : W I → Prop) (S : W I → Bool) (l : List (W I))
    (nine : l.length = 9) (zero : H (fun _ => 0))
    (closed : ∀ a b, H a → H b → H (sub a b))
    (stable : ∀ a b, B a → H b → B (sub a b))
    (another : ∀ x, B x → ∃ v, B v ∧ ¬H (sub x v))
    (ok : valid (fun x => S x = true))
    (cap : ∀ a b, B a → B b → ¬H (sub a b) → loss l S a + loss l S b ≤ 5) :
    valid B := by
  have light (x y z : W I) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
      (lt : loss l S x + loss l S y + loss l S z < 9) : sep x y z := by
    rw [← nine] at lt
    obtain ⟨t,_,a,b,c⟩ := avoid l (fun t => !(S (sub x t)))
      (fun t => !(S (sub y t))) (fun t => !(S (sub z t))) lt
    simp at a b c
    obtain ⟨i,u,v,w⟩ := ok _ _ _ a b c (cancelR t xy) (cancelR t yz) (cancelR t xz)
    exact ⟨i,fun e => u (congrArg (fun d => d-t i) e),
      fun e => v (congrArg (fun d => d-t i) e),
      fun e => w (congrArg (fun d => d-t i) e)⟩
  have pair (x y z : W I) (hx : B x) (hy : B y) (hz : B z)
      (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
      (h : H (sub x z)) : sep x y z := by
    obtain ⟨v,hv,k,choice⟩ : ∃ v, B v ∧ ¬H (sub x v) ∧ (H (sub x y) ∨ v = y) := by
      by_cases b : H (sub x y)
      · obtain ⟨v,hv,k⟩ := another x hx
        exact ⟨v,hv,k,Or.inl b⟩
      · exact ⟨y,hy,b,Or.inr rfl⟩
    let t := add x v
    have bound (u : W I) (hu : B u) (g : H (sub x u)) :
        loss l S u + loss l S (sub t u) ≤ 5 := by
      have e : sub t u = sub v (sub (fun _ => 0) (sub x u)) := by
        funext i
        exact (show ∀ a b c : Fin 3, a+b-c=b-(0-(a-c)) by decide) (x i) (v i) (u i)
      have f : B (sub t u) := e.symm ▸ stable _ _ hv (closed _ _ zero g)
      apply cap _ _ hu f
      intro eq
      apply k
      have s := closed _ _ eq g
      rw [show sub (sub u (sub t u)) (sub x u) = sub x v by
        funext i
        exact (show ∀ a b c : Fin 3, c-(a+b-c)-(a-c)=a-b by decide) (x i) (v i) (u i)] at s
      exact s
    have h1 := bound x hx (by
      rw [show sub x x = (fun _ => 0) by funext i; exact (show ∀ a : Fin 3, a-a=0 by decide) (x i)]
      exact zero)
    have h2 : loss l S y + loss l S (sub t y) ≤ 5 := by
      rcases choice with b | b
      · exact bound y hy b
      · have e : sub t y = x := by
          change sub (add x v) y = x
          rw [b]
          funext i
          exact (show ∀ a b : Fin 3, a+b-b=a by decide) (x i) (y i)
        rw [e,Nat.add_comm]
        rw [b] at k
        exact cap _ _ hx hy k
    have h3 := bound z hz h
    by_cases low : loss l S x + loss l S y + loss l S z < 9
    · exact light _ _ _ xy yz xz low
    obtain ⟨i,u,r,w⟩ := light _ _ _ (cancelL t xy) (cancelL t yz) (cancelL t xz) (by omega)
    exact ⟨i,fun e => u (congrArg (fun d => t i-d) e),
      fun e => r (congrArg (fun d => t i-d) e),
      fun e => w (congrArg (fun d => t i-d) e)⟩
  intro x y z hx hy hz xy yz xz
  by_cases a : H (sub x z)
  · exact pair x y z hx hy hz xy yz xz a
  by_cases b : H (sub x y)
  · exact (pair x z y hx hz hy xz (Ne.symm yz) xy b).right
  by_cases c : H (sub y z)
  · exact (pair y x z hy hx hz (Ne.symm xy) xz yz c).left
  have h1 := cap x y hx hy b
  have h2 := cap x z hx hz a
  have h3 := cap y z hy hz c
  exact light _ _ _ xy yz xz (by omega)
#print axioms denseCompletion
end CosetSaturation
