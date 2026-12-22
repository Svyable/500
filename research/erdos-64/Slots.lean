import Turns
namespace Eight
variable {n : Nat} {G : Graph n} {x y z a : V n}

def Has (G : Graph n) (x y : V n) (k : Nat) :=
  ∃ p, Walk G p 8 ∧ p 0 = x ∧ p 8 = y ∧ tag G p = k

def Rich (G : Graph n) (x y : V n) :=
  uniform G x y ∧ ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → Has G x y i ∨ Has G x y j

def Gap (G : Graph n) (x : V n) (t : V n × Nat) :=
  t.1 ≠ x ∧ t.1.1 = x.1 ∧ t.2 < 8 ∧
  ∀ p, Walk G p 8 → p 0 = x → p 8 = t.1 → label G p ≠ t.2

def Loss (G : Graph n) (x y : V n) (k : Nat) :=
  ∃ L : List (V n × Nat), L.Nodup ∧ L.length = k ∧ ∀ t ∈ L, Gap G x t ∧ t.1 = y

theorem budget (g : GirthTen G) (c : ¬ Cycle G 16) (small : n ≤ 50)
    (L : List (V n × Nat)) (ndL : L.Nodup) (lost : ∀ t ∈ L, Gap G x t) : L.length ≤ 8 := by
  let f := route G x
  let rank := fun i : Nat => if i < x.2.val then i else i-1
  have ri {i j : Fin n} (a : i ≠ x.2) (b : j ≠ x.2) (e : rank i.val = rank j.val) :
      i = j := by unfold rank at e; split at e <;> split at e <;> omega
  have bound (i : Fin n) (a : i ≠ x.2) : rank i.val < n-1 := by
    unfold rank; split <;> omega
  have away (w) : (f w 8).2 ≠ x.2 := fun e =>
    simple g (valid x w) 0 8 (by decide) (by decide) (Prod.ext (side (valid x w)).symm e.symm)
  let code := fun w => 8 * rank (f w 8).2.val + label G (f w)
  have inj {u v} (e : code u = code v) : u = v := by
    have d := label_lt (G:=G) (p:=f u)
    have h := label_lt (G:=G) (p:=f v)
    unfold code at e
    apply uniqueCode (G:=G) (x:=x)
    exact decode g c (valid x u) (valid x v) rfl
      (Prod.ext ((side (valid x u)).trans (side (valid x v)).symm)
        (ri (away u) (away v) (show rank (f u 8).2.val = rank (f v 8).2.val by omega)))
      (show label G (f u) = label G (f v) by omega)
  let codes := (List.finRange 384).map code
  have nd : codes.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (R := fun a b => a ≠ b)
      (fun h e => h (inj e)) (List.nodup_finRange 384))
  let pack := fun t : V n × Nat => 8 * rank t.1.2.val + t.2
  have diff {t} (h : t ∈ L) : t.1.2 ≠ x.2 := fun e =>
    (lost t h).1 (Prod.ext (lost t h).2.1 e)
  have big : (L.map pack ++ codes).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.and_mem.mp ndL |>.imp ?_),nd,?_⟩
    · intro t u h eq
      obtain ⟨ht,hu,ne⟩ := h
      have d := (lost t ht).2.2.1
      have b := (lost u hu).2.2.1
      change pack t = pack u at eq
      unfold pack at eq
      exact ne (Prod.ext (Prod.ext ((lost t ht).2.1.trans (lost u hu).2.1.symm)
        (ri (diff ht) (diff hu) (by omega))) (by omega))
    · intro i hi j hj eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hj
      have d := (lost t ht).2.2.1
      have b := label_lt (G:=G) (p:=f w)
      unfold pack code at eq
      exact (lost t ht).2.2.2 (f w) (valid x w) rfl
        (Prod.ext ((side (valid x w)).trans (lost t ht).2.1.symm)
          (ri (away w) (diff ht) (by omega))) (by omega)
  have sub : L.map pack ++ codes ⊆ List.range 392 := by
    intro i hi
    apply List.mem_range.mpr
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have := bound _ (diff ht)
      have := (lost t ht).2.2.1
      unfold pack; omega
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    have := bound _ (away w)
    have := label_lt (G:=G) (p:=f w)
    unfold code; omega
  have := big.length_le_of_subset sub
  simp only [List.length_append,List.length_map,codes,List.length_finRange,List.length_range] at this
  omega

theorem threeLoss (g : GirthTen G) (c : ¬ Cycle G 16) (sm : n ≤ 50)
    {u v w : V n} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : Loss G x u 4) (b : Loss G x v 4) (d : Loss G x w 2) : False := by
  obtain ⟨A,na,la,ha⟩ := a
  obtain ⟨B,nb,lb,hb⟩ := b
  obtain ⟨D,nd,ld,hd⟩ := d
  have no : (A ++ B ++ D).Nodup := by
    simp only [List.nodup_append,List.mem_append]
    grind
  have h := budget (x:=x) g c sm _ no (by simp only [List.mem_append]; grind)
  simp [la,lb,ld] at h

theorem poor (g : GirthTen G) (c : ¬ Cycle G 16) (ne : y ≠ x) (s : y.1 = x.1)
    (h : ¬ Rich G x y) (r : ¬ Rich G y x) : Loss G x y 2 := by
  have fail : ∃ i j : Nat, i < 8 ∧ j < 8 ∧ i ≠ j ∧
      ∀ p, Walk G p 8 → p 0 = x → p 8 = y → label G p ≠ i ∧ label G p ≠ j := by
    by_cases f : uniform G x y
    · unfold Rich at h
      simp only [f,true_and,Classical.not_forall,not_or] at h
      obtain ⟨i,j,hi,hj,d,a,b⟩ := h
      refine ⟨i,j,hi,hj,d,fun p w u v => ?_⟩
      unfold label
      rw [u,v,ite_eq_left f]
      exact ⟨fun e => a ⟨p,w,u,v,e⟩, fun e => b ⟨p,w,u,v,e⟩⟩
    have l := (orient g c x y).resolve_left f
    unfold Rich at r
    simp only [l,true_and,Classical.not_forall,not_or] at r
    obtain ⟨i,j,hi,hj,d,a,b⟩ := r
    refine ⟨i,j,hi,hj,d,fun p w u v => ?_⟩
    unfold label
    rw [u,v,ite_eq_right f]
    exact ⟨fun e => a ⟨_,w.reverse,v,u,e⟩, fun e => b ⟨_,w.reverse,v,u,e⟩⟩
  obtain ⟨i,j,hi,hj,d,h⟩ := fail
  refine ⟨[(y,i),(y,j)],by simp [d],rfl,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact ⟨⟨ne,s,hi,fun p w u v => (h p w u v).1⟩,rfl⟩
  · exact ⟨⟨ne,s,hj,fun p w u v => (h p w u v).2⟩,rfl⟩

theorem findRich (G : Graph n) (hn : 0 < n) (g : GirthTen G) (c : ¬ Cycle G 16)
    (sm : n ≤ 50) : ∃ x y a, G.E x a ∧ G.E y a ∧ x ≠ y ∧ Rich G y x := by
  let x : V n := (false,⟨0,hn⟩)
  let b := fun i : Fin 6 => G.start x ⟨i.val/2,by omega⟩
  let f := fun i : Fin 6 => G.turn x (b i) ⟨i.val%2,by omega⟩
  have adj (i) : G.E x (b i) := G.adj _ _
  have ex (i) : G.E (b i) (f i) ∧ x ≠ f i := G.exit (adj i) _
  have inj {i j} (e : f i = f j) : i = j := by
    have t : b i = b j := by
      apply Classical.byContradiction
      intro ne
      exact (ex i).2 (linear (G:=G) (by
        intro h
        obtain ⟨p,d,m,l⟩ := h
        have w : Walk G p 4 := ⟨m,by
          intro i hi
          by_cases a : i+2 < 4
          · exact l i _ (by omega) a
          rw [show i+2=4 by omega,← d]
          exact (l 0 i (by omega) (by omega)).symm⟩
        have := (g w (w.cut 0 (by decide)) rfl d.symm (by decide)).1
        contradiction) ne (adj i) (adj j) (G.symm (ex i).1) (by rw [e];exact G.symm (ex j).1))
    have u := congrArg Fin.val (G.inj x ⟨i.val/2,by omega⟩ ⟨j.val/2,by omega⟩ t)
    change G.turn x (b i) _ = G.turn x (b j) _ at e
    rw [t] at e
    have v := congrArg Fin.val (G.distinct (adj j) _ _ e)
    simp only at u v
    omega
  apply Classical.byContradiction
  intro h
  have losses (i) : Loss G x (f i) 2 := by
    have same := G.side (ex i).1
    rw [G.side (adj i),Bool.not_not] at same
    exact poor g c (ex i).2.symm same
      (fun r => h ⟨_,_,_,G.symm (ex i).1,adj i,(ex i).2.symm,r⟩)
      (fun r => h ⟨_,_,_,adj i,G.symm (ex i).1,(ex i).2,r⟩)
  let L := fun i => Classical.choose (losses i)
  have spec (i) : (L i).Nodup ∧ (L i).length = 2 ∧ ∀ t ∈ L i, Gap G x t ∧ t.1 = f i :=
    Classical.choose_spec (losses i)
  have nd : ((List.finRange 6).flatMap L).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (spec i).1,(List.nodup_finRange 6).imp ?_⟩
    intro i j ne t ht u hu eq
    subst u
    exact ne (inj (((spec i).2.2 t ht).2.symm.trans ((spec j).2.2 t hu).2))
  have k := budget (x:=x) g c sm _ nd (by
    intro t ht
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp ht
    exact ((spec i).2.2 _ m).1)
  have len (i) : (L i).length = 2 := (spec i).2.1
  rw [List.length_flatMap] at k
  simp only [len] at k
  contradiction
end Eight
