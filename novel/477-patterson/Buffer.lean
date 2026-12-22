import Positions
namespace Patterson
open Rofa
set_option maxHeartbeats 4000000

/-- A prescribed start with uniform control at every later index. -/
private theorem steady (n : Nat) (hn : 5≤n) :
    ∃ f, Alpha n f ∧ f 0=1 ∧ ∀ i, i≤n → i/2≤f i+3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases t : n<8
    · obtain ⟨f,h,e⟩ := start n 1 (by omega) (by omega)
      exact ⟨f,h,e,by intros; omega⟩
    obtain ⟨f,h,e,b⟩ := ih (n-3) (by omega) (by omega)
    have y := join (simple 2).revPath h (by simp [rev,wale,e])
    rw [show 2+1+(n-3)=n by omega] at y
    refine ⟨_,y,rfl,?_⟩
    intro i hi
    have := b (i-(2+1)) (by omega)
    unfold splice
    split <;> omega

def Buffered (L j x c : Nat) := ∃ f, Alpha L f ∧ f j=0 ∧ c/2+1≤f x

private theorem direct {L j x c m : Nat} (hp : j=m ∨ j=m-1)
    (hx : x+c+2≤m ∨ m<x ∧ c+2≤m)
    (lo : m<L) (fit : 2*(m/2)≤L-m-1) (ok : L-m-1≠4*(m/2)) :
    Buffered L j x c := by
  obtain ⟨f,h,e⟩ := start (L-m-1) (m/2) fit (.inl ok)
  have y := join (simple m).revPath h (by simp [rev,wale,e])
  rw [show m+1+(L-m-1)=L by omega] at y
  refine ⟨_,y,?_,?_⟩
  · simp only [splice,rev,wale,show j<m+1 by omega,↓reduceIte]; omega
  · unfold splice rev wale
    split <;> omega

private theorem middle {L j x c : Nat} (big : 2*c+12≤j)
    (hx : x=c ∨ j+1<x)
    (fit : 2*((j+1)/2-1)≤L-j-2) (ok : L-j-2≠4*((j+1)/2-1)) :
    Buffered L j x c := by
  obtain ⟨f,h,e,b⟩ := steady (j-2) (by omega)
  have q := join (simple 2).revPath h (by simp [rev,wale,e])
  rw [show 2+1+(j-2)=j+1 by omega] at q
  obtain ⟨g,hg,z⟩ := start (L-j-2) _ fit (.inl ok)
  have y := join q.revPath hg (by simp [rev,splice,wale,z]; omega)
  rw [show j+1+1+(L-j-2)=L by omega] at y
  refine ⟨_,y,?_,?_⟩
  · simp only [splice,rev,wale,show j<j+1+1 by omega,↓reduceIte,
      show j+1-j=1 by omega]; rfl
  · have := b (j+1-x-(2+1)) (by omega)
    simp only [splice,rev]
    (repeat' split) <;> omega

private theorem nested {L j c u : Nat} (near : c<j) (wide : 5*c+30≤L)
    (small : j<2*c+12) (hu : c/2+1≤(u+1)/2) (ub : u≤c+5)
    (fit : 2*(u/2)≤j-1) (ok : j-1≠4*(u/2))
    (out : L-(j+u)-1≠4*((j+u)/2-u/2)) :
    Buffered L j c c := by
  obtain ⟨f,h,e⟩ := start (j-1) _ fit (.inl ok)
  have q := join (simple u).revPath h (by simp [rev,wale,e])
  rw [show u+1+(j-1)=j+u by omega] at q
  obtain ⟨g,hg,z⟩ := start (L-(j+u)-1) ((j+u)/2-u/2) (by omega) (.inl out)
  have y := join q.revPath hg (by simp [rev,splice,wale,z]; omega)
  rw [show j+u+1+(L-(j+u)-1)=L by omega] at y
  refine ⟨_,y,?_,?_⟩
  · simp only [splice,rev,wale,show j<j+u+1 by omega,↓reduceIte,
      show j+u-j=u by omega,show u<u+1 by omega]; omega
  · simp only [splice,rev,show c<j+u+1 by omega,↓reduceIte,
      show ¬j+u-c<u+1 by omega]
    omega

private theorem frontBuffer {L j x c : Nat} (big : 2*c+12≤j) (half : 2*j≤L)
    (hx : x=c ∨ j+1<x) : Buffered L j x c := by
  by_cases h : 2*(j/2)≤L-j-1 ∧ L-j-1≠4*(j/2)
  · exact direct (m:=j) (.inl rfl) (by omega) (by omega) h.1 h.2
  exact middle big hx (by omega) (by omega)

theorem pathBuffer {L j c : Nat} (hc : 2≤c) (wide : 5*c+30≤L)
    (lo : c<j) (hi : j≤L) : Buffered L j c c := by
  by_cases small : j<2*c+12
  · by_cases close : j-1<2*(c/2+1)
    · exact nested (u:=2*(c/2)+1) lo wide small (by omega) (by omega)
        (by omega) (by omega) (by omega)
    obtain ⟨v,hv,ub,fit,ok⟩ : ∃ v, c/2+1≤v ∧ 2*v≤c+4 ∧ 2*v≤j-1 ∧ j-1≠4*v := by
      by_cases t : j-1=4*(c/2+1)
      · exact ⟨c/2+2,by omega,by omega,by omega,by omega⟩
      exact ⟨c/2+1,by omega,by omega,by omega,t⟩
    by_cases t : L-(j+2*v)-1=4*((j+2*v)/2-(2*v)/2)
    · exact nested (u:=2*v+1) lo wide small (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact nested (u:=2*v) lo wide small (by omega) (by omega) (by omega)
      (by omega) t
  by_cases half : 2*j≤L
  · exact frontBuffer (by omega) half (.inl rfl)
  have r : Buffered L (L-j) (L-c) c := by
    by_cases far : 2*c+12≤L-j
    · exact frontBuffer far (by omega) (.inr (by omega))
    by_cases mid : c+2≤L-j
    · by_cases t : L-(L-j)-1=4*((L-j)/2)
      · exact direct (m:=L-j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact direct (m:=L-j) (.inl rfl) (by omega) (by omega) (by omega) t
    let p := c+3
    obtain ⟨w,hw,zw⟩ := position p (L-j) (by unfold p; omega) (by unfold p; omega)
    have pc : c+2≤p := by unfold p; omega
    have pl : p<L-c := by unfold p; omega
    obtain ⟨g,hg,e⟩ := start (L-p-1) (p/2-w p) (by unfold p; omega) (by unfold p; omega)
    have b' := hw.bound p (by omega)
    unfold cap at b'
    have y := join hw hg (by omega)
    rw [show p+1+(L-p-1)=L by omega] at y
    exact ⟨_,y,by simp [splice,show L-j<p+1 by omega,zw],
      by unfold splice; split <;> omega⟩
  obtain ⟨f,h,z,b⟩ := r
  exact ⟨_,h.revPath,z,b⟩

theorem noHubBuffer (L c : Nat) : ¬ Buffered L c c c := by
  rintro ⟨_,_,z,b⟩
  omega

end Patterson
