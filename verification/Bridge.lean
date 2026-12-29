import Savings
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 3000000
variable {n d:ℕ} {A:Region} {P:Finset ℕ}
-- Nonempty alternatives specify both extrema, including a singleton.
def spans (n:ℕ) (S:ℕ→Prop) (x y:ℕ):Prop:=
 (x=n ∧ y=n ∧ ∀i,¬S i) ∨
 (x+y<n ∧ S x ∧ S (n-1-y) ∧ ∀i,S i→x≤i ∧ i+y<n)
def alarm (P:Finset ℕ) (S:ℕ→Prop):Prop:=∃i∈P,S i
theorem hitImage (n:ℕ) (P:Finset ℕ) (x y:ℕ):
    hits n P x y ↔ ∃S,spans n S x y ∧ alarm P S:=by
  constructor
  · rintro ⟨i,u,e,g⟩
    exact ⟨fun a=>a=x ∨ a=n-1-y ∨ a=i,Or.inr ⟨by omega,Or.inl rfl,Or.inr (Or.inl rfl),
      fun a w=>by change a=x ∨ a=n-1-y ∨ a=i at w;omega⟩,i,u,Or.inr (Or.inr rfl)⟩
  rintro ⟨S,h,i,k,w⟩
  rcases h with ⟨_,_,b⟩|⟨_,_,_,b⟩
  · exact False.elim (b i w)
  exact ⟨i,k,b i w⟩
theorem missImage (n:ℕ) (P:Finset ℕ) (x y:ℕ):
    misses n P x y ↔ ∃S,spans n S x y ∧ ¬alarm P S:=by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨p,u,v⟩)
    · exact ⟨fun _=>False,Or.inl ⟨rfl,rfl,fun _ h=>h⟩,fun ⟨_,_,w⟩=>w⟩
    refine ⟨fun i=>i=x ∨ i=n-1-y,Or.inr ⟨p,Or.inl rfl,Or.inr rfl,?_⟩,?_⟩
    · intro i h;change i=x ∨ i=n-1-y at h;omega
    rintro ⟨i,k,w⟩
    change i=x ∨ i=n-1-y at w
    rcases w with rfl|rfl
    · exact u k
    exact v k
  rintro ⟨S,(⟨a,b,_⟩|⟨g,h,k,_⟩),t⟩
  · exact Or.inl ⟨a,b⟩
  exact Or.inr ⟨g,fun u=>t ⟨x,u,h⟩,fun v=>t ⟨_,v,k⟩⟩
theorem asPlan (n:ℕ) (s:Axis d A):Plan false n d A:=by
  induction s with
  | leaf h=>exact .leaf h
  | row k _ _ L R=>
    apply Plan.cut k 0 (Or.inr (Or.inl rfl))
    · simpa using L
    simpa using R
  | col k _ _ L R=>
    apply Plan.cut 0 k (Or.inl rfl)
    · simpa using L
    simpa using R
theorem axisSuite (s:Axis d A) (g:∀x y,A x y→worlds n x y):Suite false n d A:=
  toSuite (asPlan n s) (fun x y h=>⟨h,g x y h⟩)
theorem physical (s:wired n d P):
    Suite false n d (hits n P) ∧ Suite false n d (misses n P):=by
  constructor
  · apply axisSuite s.1
    rintro x y ⟨i,_,a,b⟩
    exact Or.inl (by omega)
  apply axisSuite s.2
  rintro x y (e|⟨h,_⟩)
  · exact Or.inr e
  exact Or.inl h
-- At a vertical or horizontal cut c, a left child has i≤c,
-- and a right child has c<j. Only one extreme in the other child matters.
def touches (P:Finset ℕ) (i j:ℕ):Prop:=∃k∈P,i≤k ∧ k≤j
theorem rightSummary (Q:Finset ℕ) (h:Q.Nonempty) {i c:ℕ}
    (l:i≤c) (r:∀a∈Q,c<a) (j:ℕ):touches Q i j ↔ Q.min' h≤j:=by
  constructor
  · rintro ⟨k,w,_,b⟩;exact (min'_le Q k w).trans b
  intro z
  have u:=min'_mem Q h
  exact ⟨_,u,l.trans (r _ u).le,z⟩
theorem leftSummary (Q:Finset ℕ) (h:Q.Nonempty) {j c:ℕ}
    (l:c<j) (r:∀a∈Q,a≤c) (i:ℕ):touches Q i j ↔ i≤Q.max' h:=by
  constructor
  · rintro ⟨k,w,b,_⟩;exact b.trans (le_max' Q k w)
  intro z
  have u:=max'_mem Q h
  exact ⟨_,u,z,(r _ u).trans l.le⟩
#print axioms hitImage
#print axioms missImage
#print axioms physical
#print axioms rightSummary
#print axioms leftSummary
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
