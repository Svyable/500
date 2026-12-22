import Spectrum
import Mirror
import Branch
import Model

namespace Patterson.Mirror
set_option maxHeartbeats 4000000

def Link (m a u t b w v x y : Nat) :=
  (x=a ∧ y≠b ∧ y≠w ∧ y≠v) ∨
  (y=b ∧ x≠a ∧ x≠u ∧ x≠t) ∨
  (x=u ∧ y=m) ∨ (x=u ∧ y=v) ∨ (x=m ∧ y=w) ∨ (x=t ∧ y=w)

variable {m a u t b w v : Nat}

theorem flip {x y : Nat} :
    Link m a u t b w v x y → Link m b w v a u t y x := by
  unfold Link
  intro e
  rcases e with h|h|h|h|h|h <;> omega

theorem offset (s : Slots m a u t) (r : Slots m b w v) (d : Nat) :
    Has m a u t b w v d ↔
    ∃ x y : Fin (m+1), Link m a u t b w v x.val y.val ∧ x.val+d=y.val := by
  unfold Slots at s r
  unfold Has Link
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨⟨a,by omega⟩,⟨a+d,by omega⟩,Or.inl (by simp; omega),rfl⟩
    · refine ⟨⟨b-d,by omega⟩,⟨b,by omega⟩,Or.inr (Or.inl ?_),by simp; omega⟩
      simp; omega
    · exact ⟨⟨u,by omega⟩,⟨m,by omega⟩,by simp, h⟩
    · exact ⟨⟨u,by omega⟩,⟨v,by omega⟩,by simp, h⟩
    · omega
    · exact ⟨⟨t,by omega⟩,⟨w,by omega⟩,by simp, h⟩
  · rintro ⟨x,y,h,e⟩
    rcases h with h|h|h|h|h|h <;> omega

def Exact (m a u t b w v : Nat) (T : Tile (m+1)) :=
  ∀ x y : Fin (m+1), Link m a u t b w v x.val y.val ↔ ∃ i, T i=(x,y)

def Realized (m k : Nat) :=
  ∃ a u t b w v, Slots m a u t ∧ Slots m b w v ∧
    ∃ T : Tile (m+1), Exact m a u t b w v T ∧ Graceful (k:=k) (fun _ => T)

private theorem unique (hm : 6≤m) (p : Pair m a u t b w v)
    {x y i j : Fin (m+1)} (l : Link m a u t b w v x.val y.val)
    (q : Link m a u t b w v i.val j.val) (e : x.val+j.val=y.val+i.val) : x=i := by
  have s := p.1.1
  have r := p.2.1
  unfold Slots at s r
  unfold Link at l q
  obtain ⟨rfl,rfl,rows⟩ := rigidity hm p
  unfold Rows at rows
  apply Fin.ext
  rcases l with h|h|h|h|h|h <;> rcases q with g|g|g|g|g|g <;> omega

abbrev Ix (m : Nat) := Fin (2*(m+1-1))

def Index (m i x y : Nat) :=
  (i<m ∧ x+i+1=y) ∨ (m≤i ∧ y+i+1=x+m)

private theorem arrange (p : Pair m a u t b w v)
    (uniq : ∀ {x y i j : Fin (m+1)}, Link m a u t b w v x.val y.val →
      Link m a u t b w v i.val j.val → x.val+j.val=y.val+i.val → x=i)
    (k : Nat) : Realized m k := by
  have s := p.1.1
  have r := p.2.1
  have get (i : Ix m) : ∃ z : Fin (m+1) × Fin (m+1),
      Link m a u t b w v z.1.val z.2.val ∧ Index m i.val z.1.val z.2.val := by
    by_cases h : i.val<m
    · obtain ⟨x,y,l,e⟩ := (offset s r _).mp (p.1.2.2 (i.val+1) (by omega) h)
      exact ⟨(x,y),l,Or.inl ⟨h,by dsimp; omega⟩⟩
    · obtain ⟨y,x,l,e⟩ := (offset r s _).mp (p.2.2.2 (i.val+1-m) (by omega) (by omega))
      exact ⟨(x,y),flip l,Or.inr ⟨by omega,by dsimp; omega⟩⟩
  let T : Tile (m+1) := fun i => Classical.choose (get i)
  have spec (i : Ix m) : Link m a u t b w v (T i).1.val (T i).2.val ∧
      Index m i.val (T i).1.val (T i).2.val := Classical.choose_spec (get i)
  refine ⟨a,u,t,b,w,v,s,r,T,?_,(criterion _ (by omega)).2 ?_⟩
  · intro x y
    constructor
    · intro l
      have ne : x.val≠y.val := fun e => p.1.2.1 ((offset s r 0).mpr ⟨x,y,l,by omega⟩)
      let i : Ix m := ⟨if x.val<y.val then y.val-x.val-1 else m+x.val-y.val-1,by split <;> omega⟩
      obtain ⟨q,d⟩ := spec i
      have u' : Index m i.val x.val y.val := by unfold Index; dsimp [i]; split <;> omega
      unfold Index at d u'
      have e := uniq q l (by omega)
      refine ⟨i,Prod.ext e (Fin.ext ?_)⟩
      rw [e] at d
      change (T i).2.val=y.val
      omega
    · rintro ⟨i,eq⟩
      have := (spec i).1
      rw [eq] at this
      exact this
  · intro _
    constructor
    · intro i e
      have d := (spec i).2
      unfold Index at d
      rw [e] at d
      omega
    · intro i j eq
      have d := (spec i).2
      have f := (spec j).2
      unfold Index at d f
      apply Fin.ext
      omega

private theorem complete {T : Tile (m+1)} (hm : 5≤m) (bal : Balanced T)
    (x y : Nat) (hx : x≤m) (hy : y≤m) (ne : x≠y) :
    ∃ i, (T i).1.val+y=(T i).2.val+x := by
  let pick (i : Nat) : Ix m := ⟨i%(2*m),by have := Nat.mod_lt i (show 0<2*m by omega); omega⟩
  let f (i : Nat) := if (T (pick i)).1.val < (T (pick i)).2.val then
    (T (pick i)).2.val-(T (pick i)).1.val-1 else
    m+(T (pick i)).1.val-(T (pick i)).2.val-1
  have idx (i) : Index m (f i) (T (pick i)).1.val (T (pick i)).2.val ∧ f i≤2*m-1 := by
    have nz : (T (pick i)).1.val≠(T (pick i)).2.val := fun e => bal.1 _ (Fin.ext e)
    unfold f Index
    split <;> omega
  have inj (i j) (hi : i≤2*m-1) (hj : j≤2*m-1) (e : f i=f j) : i=j := by
    have u := (idx i).1
    have v := (idx j).1
    unfold Index at u v
    have eq := congrArg Fin.val (bal.2 (pick i) (pick j) (by omega))
    simpa only [pick,Nat.mod_eq_of_lt (show i<2*m by omega),Nat.mod_eq_of_lt (show j<2*m by omega)] using eq
  let z := if x<y then y-x-1 else m+x-y-1
  obtain ⟨i,_,e⟩ := Mixed.onto (fun i _ => (idx i).2) inj z (by unfold z; split <;> omega)
  have d := (idx i).1
  unfold Index at d
  refine ⟨pick i,?_⟩
  unfold z at e
  split at e <;> omega

theorem classification (m k : Nat) (hm : 5≤m) (hk : 0<k) :
    Realized m k ↔ m=5 ∨ 2∣m ∨ 3∣m := by
  rw [← spectrum m hm]
  constructor
  · rintro ⟨a,u,t,b,w,v,s,r,T,ex,gr⟩
    have bal := (criterion _ (by omega)).mp gr ⟨0,hk⟩
    change Balanced T at bal
    have nz (x y : Fin (m+1)) (l : Link m a u t b w v x.val y.val) (e : x.val+0=y.val) : False := by
      obtain ⟨i,h⟩ := (ex x y).mp l
      have := bal.1 i
      rw [h] at this
      exact this (Fin.ext e)
    refine ⟨a,u,t,b,w,v,⟨s,?_,?_⟩,⟨r,?_,?_⟩⟩
    · intro h
      obtain ⟨x,y,l,e⟩ := (offset s r 0).mp h
      exact nz x y l e
    · intro d hd bd
      obtain ⟨i,e⟩ := complete hm bal 0 d (by omega) bd (by omega)
      exact (offset s r d).mpr ⟨_,_,(ex _ _).mpr ⟨i,rfl⟩,e⟩
    · intro h
      obtain ⟨x,y,l,e⟩ := (offset r s 0).mp h
      exact nz y x (flip l) (by omega)
    · intro d hd bd
      obtain ⟨i,e⟩ := complete hm bal d 0 bd (by omega) (by omega)
      exact (offset r s d).mpr ⟨(T i).2,(T i).1,flip ((ex _ _).mpr ⟨i,rfl⟩),by omega⟩
  · intro h
    by_cases e : m=5
    · subst m
      refine arrange (m:=5) (a:=0) (u:=2) (t:=1) (b:=1) (w:=0) (v:=3) ?_ ?_ k
      all_goals
        first
        | (unfold Pair Side Slots Has
           refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩ <;> intros <;> omega)
        | (intros; apply Fin.ext; unfold Link at *; omega)
    obtain ⟨a,u,t,b,w,v,p⟩ := h
    exact arrange p (unique (by omega) p) k

/-- Exactly when pairing succeeds despite failure at the individual root. -/
theorem rescueIff (m k : Nat) (hm : 5≤m) (hk : 0<k) :
    (¬ Rooted m ∧ Realized m k) ↔ m=5 ∨ m%12=2 ∨ m%12=10 := by
  rw [localCriterion m hm, classification m k hm hk]
  omega

#print axioms classification
#print axioms rescueIff
end Patterson.Mirror
