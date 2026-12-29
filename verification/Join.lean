import Bridge
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 2200000
-- Physical intervals use inclusive left and right endpoints here.
def after (S:Finset ℕ) (i:ℕ):Prop:=∃x∈S,i≤x
def before (S:Finset ℕ) (j:ℕ):Prop:=∃x∈S,x≤j
def window (A:Region) (L P R:Finset ℕ):Region:=fun i j=>
  A i j ∧ (after L i ∨ touches P i j ∨ before R j)
variable {A B C:Region} {d cut:ℕ} {L R P Q P' Q':Finset ℕ}
theorem crossL (h:∀x∈Q,cut<x) (b:∀i j,B i j→i≤cut):
    window B L (P∪Q) R = window B L P (Q∪R):=by
  funext i j;apply propext
  simp only [window,after,before,touches,mem_union]
  constructor
  · rintro ⟨e,z|⟨x,xp|xq,g,k⟩|z⟩
    · exact ⟨e,Or.inl z⟩
    · exact ⟨e,Or.inr (Or.inl ⟨x,xp,g,k⟩)⟩
    · exact ⟨e,Or.inr (Or.inr ⟨x,Or.inl xq,k⟩)⟩
    obtain ⟨x,u,v⟩:=z
    exact ⟨e,Or.inr (Or.inr ⟨x,Or.inr u,v⟩)⟩
  rintro ⟨e,z|⟨x,xp,g,k⟩|⟨x,xq|xr,k⟩⟩
  · exact ⟨e,Or.inl z⟩
  · exact ⟨e,Or.inr (Or.inl ⟨x,Or.inl xp,g,k⟩)⟩
  · exact ⟨e,Or.inr (Or.inl ⟨x,Or.inr xq,(b i j e).trans (h _ xq).le,k⟩)⟩
  exact ⟨e,Or.inr (Or.inr ⟨x,xr,k⟩)⟩
theorem crossR (h:∀x∈P,x≤cut) (b:∀i j,C i j→cut<j):
    window C L (P∪Q) R = window C (L∪P) Q R:=by
  funext i j;apply propext
  simp only [window,after,before,touches,mem_union]
  constructor
  · rintro ⟨e,⟨x,l,g⟩|⟨x,xp|xq,g,k⟩|z⟩
    · exact ⟨e,Or.inl ⟨x,Or.inl l,g⟩⟩
    · exact ⟨e,Or.inl ⟨x,Or.inr xp,g⟩⟩
    · exact ⟨e,Or.inr (Or.inl ⟨x,xq,g,k⟩)⟩
    exact ⟨e,Or.inr (Or.inr z)⟩
  rintro ⟨e,⟨x,l|xp,g⟩|⟨x,xq,g,k⟩|z⟩
  · exact ⟨e,Or.inl ⟨x,l,g⟩⟩
  · exact ⟨e,Or.inr (Or.inl ⟨x,Or.inl xp,g,(h _ xp).trans (b i j e).le⟩)⟩
  · exact ⟨e,Or.inr (Or.inl ⟨x,Or.inr xq,g,k⟩)⟩
  exact ⟨e,Or.inr (Or.inr z)⟩
theorem beforeMin (S:Finset ℕ) (e:S.Nonempty) (i:ℕ):before S i↔S.min' e≤i:=by
  constructor
  · rintro ⟨x,u,g⟩;exact (min'_le S x u).trans g
  exact fun h=>⟨_,min'_mem S e,h⟩
theorem afterMax (S:Finset ℕ) (e:S.Nonempty) (i:ℕ):after S i↔i≤S.max' e:=by
  constructor
  · rintro ⟨x,u,g⟩;exact g.trans (le_max' S x u)
  exact fun h=>⟨_,max'_mem S e,h⟩
def compatible (P P':Finset ℕ):Prop:=
  P.card=P'.card ∧ (∀i,after P i↔after P' i) ∧ ∀i,before P i↔before P' i
theorem independent (p:∀x∈P,x≤cut) (q:∀x∈Q,cut<x)
    (b:∀i j,B i j→i≤cut) (c:∀i j,C i j→cut<j)
    (u:compatible P P') (v:compatible Q Q'):
    (Axis d (window B L (P∪Q) R) ∧ Axis d (window C L (P∪Q) R)) ↔
    (Axis d (window B L P (Q'∪R)) ∧ Axis d (window C (L∪P') Q R)):=by
  rw [crossL q b,crossR p c]
  have f:before (Q∪R)=before (Q'∪R):=by
    funext j;apply propext
    have t (S:Finset ℕ):before (S∪R) j↔before S j ∨ before R j:=by
      simp only [before,mem_union];grind
    rw [t,t,v.2.2]
  have g:after (L∪P)=after (L∪P'):=by
    funext i;apply propext
    have t (S:Finset ℕ):after (L∪S) i↔after L i ∨ after S i:=by
      simp only [after,mem_union];grind
    rw [t,t,u.2.1]
  unfold window
  rw [f,g]
theorem splitCost (w:ℕ→ℕ) (p:∀x∈P,x≤cut) (q:∀x∈Q,cut<x):
    (∑x∈P∪Q,w x)=(∑x∈P,w x)+(∑x∈Q,w x) ∧ (P∪Q).card=P.card+Q.card:=by
  have e:Disjoint P Q:=Finset.disjoint_left.mpr (fun _ a b=>Nat.not_le.mpr (q _ b) (p _ a))
  exact ⟨sum_union e,card_union_of_disjoint e⟩
#print axioms beforeMin
#print axioms afterMax
#print axioms independent
#print axioms splitCost
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
