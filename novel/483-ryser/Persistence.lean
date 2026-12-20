import Basin

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p q t : Order n} {s u i j x y : Fin n}

def Single (L : Square n) (p : Order n) (i : Fin n) :=
  ∀ r, sym L p i = sym L p r → r = i

theorem guarded (h : Locked L p t) (f : Fix L p t s i j) :
    Single L p i ∧ Single L p j := by
  obtain ⟨_,b,e⟩ := h
  have g := singleton_barrier f (b.cap _ e) (fun ok =>
    Nat.not_le_of_gt (less f.left f.right f.src) (b.block _ e i j ok))
  exact ⟨fun r => g i r (.inl rfl),fun r => g j r (.inr rfl)⟩

/-- Exchanges within the disagreement set that spend neither hole. -/
inductive Chain (L : Square n) (t p : Order n) : Order n → Prop
  | nil : Chain L t p p
  | step {q : Order n} (prev : Chain L t p q) (x y : Fin n)
      (dx : x ∈ diff q t) (dy : y ∈ diff q t)
      (same : ∀ a, a ∈ diag L q → ∃ r, r ≠ x ∧ r ≠ y ∧ sym L q r = a) :
      Chain L t p (swap q x y)

private theorem inside (dx : x ∈ diff p t) (dy : y ∈ diff p t) :
    (diff (swap p x y) t).length ≤ (diff p t).length := by
  have nd : (diff (swap p x y) t).Nodup := (List.nodup_finRange _).filter _
  apply nd.length_le_of_subset
  intro a ha
  by_cases ax : a = x
  · rwa [ax]
  by_cases ay : a = y
  · rwa [ay]
  simpa [in_diff,swap,ax,ay] using ha

theorem persistence (tr : Transversal L (cols t)) (h : Locked L p t)
    (f : Fix L p t s i j) (path : Chain L t p q) :
    Locked L q t ∧ q i = p i ∧ q j = p j ∧ Fix L q t s i j ∧
    Single L q i ∧ Single L q j := by
  induction path with
  | nil => exact ⟨h,rfl,rfl,f,guarded h f⟩
  | @step w _ a b da db same ih =>
    obtain ⟨lock,wi,wj,fw,si,sj⟩ := ih
    have stable (z) (sz : Single L w z) : swap w a b z = w z := by
      obtain ⟨r,ra,rb,e⟩ := same _ (present L w z)
      have := sz r e.symm
      subst r
      simp [swap,ra,rb]
    have ia := stable i si
    have ja := stable j sj
    have sub : holes L (swap w a b) ⊆ holes L w := by
      intro c hc
      apply mem_holes.mpr
      intro old
      obtain ⟨r,ra,rb,e⟩ := same _ old
      apply mem_holes.mp hc
      rw [← e]
      simpa [sym,swap,ra,rb] using present L (swap w a b) r
    have len := (lock.size tr).1
    have nxt := lock.next a b (Nat.le_trans ((hdnd L _).length_le_of_subset sub)
      (by omega)) (inside da db)
    have pm := Ryser.full (hdnd L _) sub ((nxt.size tr).1.trans len.symm)
    have ff : Fix L (swap w a b) t s i j :=
      ⟨pm.symm.subset fw.miss,ja.trans fw.src,fw.label,fw.ne,
        by simpa [in_diff,ia] using fw.left,by simpa [in_diff,ja] using fw.right⟩
    exact ⟨nxt,ia.trans wi,ja.trans wj,ff,guarded nxt ff⟩

/-- Moving a hole through a repeated row forces the displaced symbol
    to become the new hole. Its two target endpoints are now singletons. -/
theorem regenerate (tr : Transversal L (cols t)) (h : Locked L p t)
    (pair : ∀ a, a ∈ holes L p ↔ a = s ∨ a = u)
    (dx : x ∈ diff p t) (dy : y ∈ diff p t)
    (dup : ∃ z, z ≠ x ∧ sym L p z = sym L p x) (hit : L x (p y) = s) :
    let r := swap p x y
    Locked L r t ∧ (holes L r).Perm [u,sym L p y] ∧
      ∃ a b, Fix L r t (sym L p y) a b ∧ Single L r a ∧ Single L r b := by
  let r := swap p x y
  have got : s ∈ diag L r :=
    List.mem_map.mpr ⟨x,List.mem_finRange _,by simp [r,swap,hit]⟩
  have sub : holes L r ⊆ [u,sym L p y] := by
    intro c hc
    have miss := mem_holes.mp hc
    rw [List.mem_cons,List.mem_singleton]
    by_cases old : c ∈ diag L p
    · right
      obtain ⟨a,_,ea⟩ := List.mem_map.mp old
      change sym L p a = c at ea
      obtain ⟨z,zx,ez⟩ := dup
      obtain ⟨w,wx,ew⟩ : ∃ w, w ≠ x ∧ sym L p w = c := by
        by_cases ax : a = x
        · subst a; exact ⟨z,zx,ez.trans ea⟩
        exact ⟨a,ax,ea⟩
      by_cases wy : w = y
      · subst w; exact ew.symm
      apply False.elim (miss _)
      rw [← ew]
      simpa [r,sym,swap,wx,wy] using present L r w
    · left
      rcases (pair c).mp (mem_holes.mpr old) with e|e
      · exact False.elim (miss (e.symm ▸ got))
      exact e
  have nxt := h.next x y ((hdnd L r).length_le_of_subset sub) (inside dx dy)
  have pm := Ryser.full (hdnd L r) sub (nxt.size tr).1
  have v : Valid r := by obtain ⟨_,c,e⟩ := nxt; exact c.valid _ e
  obtain ⟨a,b,ff⟩ := chooseFix v tr (s := sym L p y) (pm.symm.subset (by simp))
  exact ⟨nxt,pm,a,b,ff,guarded nxt ff⟩

end Ryser.Exchange

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p t : Order n} {s u i j x y : Fin n}

/-- Spending s away from the request for u preserves both of u's guards
    and adds a guard pair for the new request. The pairs can overlap. -/
theorem relay (tr : Transversal L (cols t)) (h : Locked L p t)
    (pair : ∀ a, a ∈ holes L p ↔ a = s ∨ a = u)
    (dx : x ∈ diff p t) (dy : y ∈ diff p t)
    (dup : ∃ z, z ≠ x ∧ sym L p z = sym L p x) (hit : L x (p y) = s)
    (f : Fix L p t u i j) (yi : y ≠ i) (yj : y ≠ j) :
    let r := swap p x y
    Locked L r t ∧ Fix L r t u i j ∧ Single L r i ∧ Single L r j ∧
    sym L r y ≠ sym L p i ∧ sym L r y ≠ sym L p j ∧
    ∃ a b, Fix L r t (sym L p y) a b ∧ Single L r a ∧ Single L r b := by
  obtain ⟨lock,pm,next⟩ := regenerate tr h pair dx dy dup hit
  obtain ⟨z,zx,e⟩ := dup
  have xi : x ≠ i := by
    rintro rfl
    exact zx ((guarded h f).1 z e.symm)
  have xj : x ≠ j := by
    rintro rfl
    exact zx ((guarded h f).2 z e.symm)
  have ei : swap p x y i = p i := by simp [swap,Ne.symm xi,Ne.symm yi]
  have ej : swap p x y j = p j := by simp [swap,Ne.symm xj,Ne.symm yj]
  have ff : Fix L (swap p x y) t u i j :=
    ⟨pm.symm.subset (by simp),ej.trans f.src,f.label,f.ne,
      by simpa [in_diff,ei] using f.left, by simpa [in_diff,ej] using f.right⟩
  obtain ⟨a,b⟩ := guarded lock ff
  refine ⟨lock,ff,a,b,?_,?_,next⟩
  · exact fun eq => yi (a y (by simpa [sym,ei] using eq.symm))
  · exact fun eq => yj (b y (by simpa [sym,ej] using eq.symm))

end Ryser.Exchange
