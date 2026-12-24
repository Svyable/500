import ClockProof
import Target
namespace Cross
open Clock List
def Has (n : Nat) (es : List E) := ∃ c, History c n es

theorem orient {n es} (h : Has n es) (l : Bool) :
    Has n (if l then es.map (Clock.flip n) else es) := by
  obtain ⟨c,h⟩ := h
  cases l
  · exact ⟨_,h⟩
  · exact ⟨_,History.reflect h⟩

theorem bounds {a b xs} (g : Trace a b xs) : ∀ e ∈ xs, e.1 ≤ a ∧ e.2 ≤ b := by
  cases g with
  | start => simp
  | step _ _ _ _ _ ok =>
    simp only [valid,Bool.and_eq_true,all_eq_true,decide_eq_true_eq] at ok
    intro e he
    have := ok.1.2 e he
    omega

theorem inc {n i j q xs rest ys} {u v : E}
    (l : Bool) (base : List E)
    (p : ((i,j)::xs).Perm (u::rest)) (s : (v::rest).Perm ys)
    (w : u.1+u.2=v.1+v.2)
    (bd : ∀ e ∈ (i,j)::xs, e.1 ≤ i ∧ e.2 ≤ j)
    (by' : ∀ e ∈ ys, e.1 ≤ i ∧ e.2 ≤ j)
    (sz : q+i+j=n+1)
    (baseBd : ∀ e ∈ base, e.1 ≤ n+1 ∧ e.2 ≤ n+1)
    (h : Has n (if l then (xs.map (place q i) ++ base).map (Clock.flip (n+1))
                else xs.map (place q i) ++ base)) :
    Has (q+i+j) (ys.map (place q i) ++ base) := by
  let f := fun e => if l then Clock.flip (n+1) e else e
  have eq (z) : (if l then map (Clock.flip (n+1)) z else z) = map f z := by
    cases l <;> simp [f]
  rw [eq] at h
  obtain ⟨c,h⟩ := h
  have P := ((p.map (place q i)).append_right base).map f
  have S := ((s.map (place q i)).append_right base).map f
  have top : f (place q i (i,j)) = (0,n+1) := by cases l <;> simp [f,place,Clock.flip,sz]
  simp only [map_cons,cons_append,top] at P S
  have du := bd u (p.mem_iff.mpr mem_cons_self)
  have dv := by' v (s.mem_iff.mp mem_cons_self)
  have hv : (f (place q i v)).1 ≤ (f (place q i v)).2 ∧ (f (place q i v)).2 ≤ n+1 := by
    cases l <;> simp only [f,place,Clock.flip,Bool.false_eq_true,↓reduceIte] <;> omega
  have ww : wt (f (place q i u)) = wt (f (place q i v)) := by
    cases l <;> simp only [wt,f,place,Clock.flip,Bool.false_eq_true,↓reduceIte] <;> omega
  have z := History.step h P hv.1 hv.2 ww S
  rw [sz]
  cases l
  · exact ⟨_,by simpa [f,Function.comp_def] using z⟩
  · have t := History.reflect z
    rw [map_map] at t
    have inv : map (Clock.flip (n+1) ∘ f) (map (place q i) ys ++ base) =
        map (place q i) ys ++ base := by
      conv => rhs; rw [← map_id (l := map (place q i) ys ++ base)]
      apply map_congr_left
      intro e he
      have b : e.1 ≤ n+1 ∧ e.2 ≤ n+1 := by
        rcases mem_append.mp he with he|he
        · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
          have := by' a ha
          simp only [place];omega
        · exact baseBd e he
      apply Prod.ext <;> simp [f,Clock.flip] <;> omega
    rw [inv] at t
    exact ⟨_,t⟩

theorem lift : Lift := by
  intro a b xs g
  induction g with
  | start =>
    intro c q es h
    have k : offset 0 = id := by funext e; simp [offset]
    exact ⟨c,by simpa [expand,k] using h⟩
  | @step a b i j xs rest ys u v tr ij p s w ok ih =>
    intro c q es h
    let l := decide (i = a+1)
    have sz : q+i+j=q+a+b+1 := by omega
    apply inc l (es.map (offset i)) p s w _ (bounds (Trace.step tr ij p s w ok)) sz
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      have := (good h).2.1 _ hx
      simp only [offset];omega
    · have past : Has (q+a+b) (expand q a es xs) := ih c q es h
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have z := orient past true
        simp only [l,decide_true,↓reduceIte,expand,map_append,map_map] at z ⊢
        have pe : map (Clock.flip (q+a+j+1) ∘ place q (a+1)) xs =
            map (Clock.flip (q+a+j) ∘ place q a) xs := by
          apply map_congr_left; intro x hx; have := bounds tr x hx
          apply Prod.ext <;> simp only [Function.comp_apply,Clock.flip,place] <;> omega
        have oe : Clock.flip (q+a+j+1) ∘ offset (a+1) =
            Clock.flip (q+a+j) ∘ offset a := by
          funext x
          apply Prod.ext <;> simp only [Function.comp_apply,Clock.flip,offset] <;> omega
        rw [pe,oe];exact z
      · simpa [l,expand] using past
    · intro e he
      rcases mem_cons.mp he with rfl|he
      · simp
      have := bounds tr e he
      omega
end Cross
