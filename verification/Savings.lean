import Wiring
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 4200000
variable {P Q:Finset ℕ} {n m d:ℕ}
theorem axisSmaller (le:n≤m) (s:Axis d (worlds m)):Axis d (worlds n):=by
  let f:=fun x:ℕ=>if x<n then x else x+(m-n)
  have c:Cuts f:=by
    intro k
    refine ⟨if k≤m then min k n else k-(m-n),?_⟩
    intro x
    unfold f
    split_ifs <;>omega
  apply move s f f c c
  · intro x y a
    unfold worlds at *
    unfold f;split_ifs <;>omega
  intro x y i j h g a b
  unfold worlds at h g
  unfold f at a b
  split_ifs at a b <;>omega
-- The hit region is downward closed in the contact set.
theorem trimIff (h:P⊆range n) (s:Axis d (hits n P)) (e:Q⊆P):
    wired n d Q ↔ Axis d (worlds (n-Q.card)):=by
  refine ⟨fun a=>(compress (e.trans h)).mp a.2,fun g=>⟨?_,(compress (e.trans h)).mpr g⟩⟩
  apply restrictAxis s
  rintro x y ⟨i,u,f⟩;exact ⟨i,e u,f⟩
theorem threshold (h:P⊆range n) (s:wired n d P):
    ∃k≤P.card,(∀Q:Finset ℕ,Q⊆P→(wired n d Q ↔ k≤Q.card)) ∧
       (∀F:Finset ℕ,F⊆range n→wired n d F→k≤F.card) ∧
       ∃Q:Finset ℕ,Q⊆P ∧ Q.card=k ∧ wired n d Q:=by
  classical
  have somek:∃k,Axis d (worlds (n-k)):=⟨P.card,(compress h).mp s.2⟩
  let k:=Nat.find somek
  have u:Axis d (worlds (n-k)):=Nat.find_spec somek
  have l:k≤P.card:=Nat.find_min' somek ((compress h).mp s.2)
  have b (Q:Finset ℕ) (e:Q⊆P):wired n d Q ↔ k≤Q.card:=by
    rw [trimIff h s.1 e]
    exact ⟨fun t=>Nat.find_min' somek t,fun g=>axisSmaller (by omega) u⟩
  refine ⟨k,l,b,?_,?_⟩
  · intro F v f
    exact Nat.find_min' somek ((compress v).mp f.2)
  obtain ⟨A,p,r⟩:=Finset.exists_subset_card_eq l
  exact ⟨A,p,r,(b A p).mpr r.ge⟩
theorem nineteen (t:ℕ):Axis (2*t+8) (worlds (19*2^t)):=by
  apply axis (n:=19*2^t)
  apply Plan.cut (6*2^t) 0 (Or.inr (Or.inl rfl))
  · apply Plan.cut (2*2^t) 0 (Or.inr (Or.inl rfl))
    · rw [show 2*t+6=(t+1)+(t+5) by omega]
      apply box _ _ _ _ _ (0*2^t) (0*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · apply Plan.cut 0 (8*2^t) (Or.inl rfl)
      · rw [show 2*t+5=(t+2)+(t+3) by omega]
        apply box _ _ _ _ _ (2*2^t) (0*2^t)
        intro x y h
        have v:0<2^t:=by positivity
        unfold worlds at h
        simp only [pow_add];norm_num;omega
      · apply Plan.cut 0 (12*2^t) (Or.inl rfl)
        · rw [show 2*t+4=(t+2)+(t+2) by omega]
          apply box _ _ _ _ _ (2*2^t) (8*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
        · apply Plan.cut 0 (14*2^t) (Or.inl rfl)
          · rw [show 2*t+3=(t+2)+(t+1) by omega]
            apply box _ _ _ _ _ (2*2^t) (12*2^t)
            intro x y h
            have v:0<2^t:=by positivity
            unfold worlds at h
            simp only [pow_add];norm_num;omega
          · apply Plan.cut (3*2^t) 0 (Or.inr (Or.inl rfl))
            · rw [show 2*t+2=(t+0)+(t+2) by omega]
              apply box _ _ _ _ _ (2*2^t) (14*2^t)
              intro x y h
              have v:0<2^t:=by positivity
              unfold worlds at h
              simp only [pow_add];norm_num;omega
            · rw [show 2*t+2=(t+1)+(t+1) by omega]
              apply box _ _ _ _ _ (3*2^t) (14*2^t)
              intro x y h
              have v:0<2^t:=by positivity
              unfold worlds at h
              simp only [pow_add];norm_num;omega
  · apply Plan.cut (10*2^t) 0 (Or.inr (Or.inl rfl))
    · rw [show 2*t+6=(t+2)+(t+4) by omega]
      apply box _ _ _ _ _ (6*2^t) (0*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · apply Plan.cut (13*2^t) 0 (Or.inr (Or.inl rfl))
      · apply Plan.cut (11*2^t) 0 (Or.inr (Or.inl rfl))
        · rw [show 2*t+4=(t+0)+(t+4) by omega]
          apply box _ _ _ _ _ (10*2^t) (0*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
        · rw [show 2*t+4=(t+1)+(t+3) by omega]
          apply box _ _ _ _ _ (11*2^t) (0*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
      · apply Plan.cut (15*2^t) 0 (Or.inr (Or.inl rfl))
        · rw [show 2*t+4=(t+1)+(t+3) by omega]
          apply box _ _ _ _ _ (13*2^t) (0*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
        · apply Plan.cut (17*2^t) 0 (Or.inr (Or.inl rfl))
          · rw [show 2*t+3=(t+1)+(t+2) by omega]
            apply box _ _ _ _ _ (15*2^t) (0*2^t)
            intro x y h
            have v:0<2^t:=by positivity
            unfold worlds at h
            simp only [pow_add];norm_num;omega
          · apply Plan.cut (19*2^t) 0 (Or.inr (Or.inl rfl))
            · rw [show 2*t+2=(t+1)+(t+1) by omega]
              apply box _ _ _ _ _ (17*2^t) (0*2^t)
              intro x y h
              have v:0<2^t:=by positivity
              unfold worlds at h
              simp only [pow_add];norm_num;omega
            · rw [show 2*t+2=(t+1)+(t+1) by omega]
              apply box _ _ _ _ _ (19*2^t) (19*2^t)
              intro x y h
              have v:0<2^t:=by positivity
              unfold worlds at h
              simp only [pow_add];norm_num;omega
theorem twenty (t:ℕ):Limit (20*2^t) (2*t+9):=by
  have p:0<2^t:=by positivity
  have a:Limit (16*2^t) (2*t+8):=by
    intro A d x y l s
    exact fourteen t (a:=x) (b:=y) l (fun _ _ f=>s _ _ (by omega))
  have b:=widen a (t+2) (t+4) (by omega) (by rw [pow_add];norm_num;omega) (by omega)
  rw [show 2^(t+2)+16*2^t=20*2^t by rw [pow_add];ring] at b
  exact b
def frame (t:ℕ) (P:Finset ℕ):Prop:= P⊆range (28*2^t) ∧
  ∀i∈P,i<2*2^t ∨ 20*2^t≤i
theorem upperWires (t:ℕ) (h:frame t P) (c:9*2^t≤P.card):
   wired (28*2^t) (2*t+8) P:=by
  have g:=axis (hitSide (t+1))
  rw [pow_succ,show 14*(2^t*2)=28*2^t by ring,show 2*(t+1)+6=2*t+8 by omega] at g
  refine ⟨restrictAxis g ?_,(compress h.1).mpr (axisSmaller (by omega) (nineteen t))⟩
  rintro x y ⟨i,a,b,l⟩
  have u:=h.2 i a
  exact ⟨Or.inl (by omega),by omega⟩
theorem lowerWires (t:ℕ) (h:P⊆range (28*2^t)) (a:wired (28*2^t) (2*t+8) P):
   8*2^t<P.card:=by
  have u:=(compress h).mp a.2
  by_contra! l
  have k:=twenty t (a:=0) (b:=0) u (by
    intro x y e
    exact Or.inl (by omega))
  omega
theorem nine (P:Finset ℕ) (h:frame 0 P): wired 28 8 P ↔ 9≤P.card:=by
  constructor
  · intro s
    have e:=lowerWires 0 h.1 s;norm_num at e;omega
  exact fun a=>upperWires 0 h a
#print axioms threshold
#print axioms nineteen
#print axioms twenty
#print axioms upperWires
#print axioms lowerWires
#print axioms nine
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
