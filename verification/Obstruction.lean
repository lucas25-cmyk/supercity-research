import SmallCPU
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
variable {A : Region}

-- A rejecting certificate needs only two cutoffs, with an overlap on each axis.
def Pivot (A : Region) (d : ℕ) (b : Bool) (p : ℕ) : Prop :=
  (¬Axis d (fun x y => A x y ∧ valAt b x y ≤ p)) ∧
  (¬Axis d (fun x y => A x y ∧ p ≤ valAt b x y))
theorem pivotCriterion (boundedA : ∀ x y, A x y → x≤n ∧ y≤n) :
    (¬Axis (d+1) A) ↔ ∀ b : Bool, ∃ p ≤ n, Pivot A d b p := by
  classical
  constructor
  · intro fail b
    let L (p : ℕ) : Region := fun x y => A x y ∧ valAt b x y < p
    let J (p : ℕ) : Region := fun x y => A x y ∧ p ≤ valAt b x y
    have bad (k : ℕ) (left : Axis d (L k)) (right : Axis d (J k)) : False := by
      apply fail
      unfold L at left
      unfold J at right
      cases b
      · exact Axis.col _ left right
      exact Axis.row _ left right
    have notA : ¬Axis d A := by
      intro g
      exact bad 0 (restrictAxis g (fun _ _ z => z.1)) (restrictAxis g (fun _ _ z => z.1))
    have non : ¬Axis d (L (n+1)) := by
      intro e
      apply notA
      apply restrictAxis e
      intro x y a
      have := boundedA _ _ a
      exact ⟨a,by unfold valAt;split <;> omega⟩
    have ex : ∃ k, ¬Axis d (L k) := ⟨n+1,non⟩
    let k := Nat.find ex
    have e : ¬Axis d (L k) := Nat.find_spec ex
    have le : k ≤ n+1 := Nat.find_min' ex non
    have pos : 0 < k := by
      by_contra! z
      apply e
      apply Axis.leaf
      intro x y i j v _
      have t := v.2
      omega
    refine ⟨k-1,by omega,?_,?_⟩
    · intro g
      apply e
      apply restrictAxis g
      intro x y t
      exact ⟨t.1,by have := t.2;omega⟩
    exact bad (k-1) (of_not_not ((Nat.find_min ex) (show k-1 < Nat.find ex by change k-1<k;omega)))
  intro h a
  obtain ⟨c,l,r⟩ := branch boundedA a
  obtain ⟨p,_,u,v⟩ := h c.1
  rcases le_or_gt c.2.val p with t|t
  · apply v
    exact restrictAxis r (fun _ _ z => ⟨z.1,t.trans z.2⟩)
  apply u
  exact restrictAxis l (fun _ _ z => ⟨z.1,z.2.trans_lt t⟩)

-- A gap that contains over half the omissions is unique.
theorem dominant (g : ℕ → ℕ) (s : Finset ℕ) (m D : ℕ)
    (sum : ∑ i ∈ s, g i = m)
    (gap : m*m ≤ (∑ i ∈ s, (g i)*(g i)) + 2*D) (slack : 4*D < m*m) :
    ∃ i ∈ s, m < 2*g i ∧ (m-g i)*g i ≤ D := by
  have h : ∃ i ∈ s, m < 2*g i := by
    by_contra! h
    have b : 2*(∑ i ∈ s, g i*g i) ≤ m*m := calc
      _ = ∑ i ∈ s, 2*g i*g i := by rw [mul_sum];apply sum_congr rfl;intros;ring
      _ ≤ ∑ i ∈ s, m*g i := sum_le_sum fun i u => Nat.mul_le_mul_right _ (h i u)
      _ = _ := by rw [←mul_sum,sum]
    omega
  obtain ⟨i,a,b⟩ := h
  let z := ∑ j ∈ s.erase i, g j
  have q : g i + z=m := (add_sum_erase s g a).trans sum
  have est : (∑ j ∈ s.erase i, g j*g j) ≤ z*z := by
    change _ ≤ z * (∑ j ∈ s.erase i, g j)
    rw [mul_sum]
    apply sum_le_sum
    intro j t
    apply Nat.mul_le_mul_right
    exact single_le_sum (f:=g) (fun u _ => Nat.zero_le _) t
  rw [←add_sum_erase s (fun j => g j*g j) a,←q] at gap
  refine ⟨i,a,b,?_⟩
  rw [show m-g i=z by omega]
  nlinarith
#print axioms pivotCriterion
#print axioms dominant

-- Indices refer to sites, with i and j inclusive and the open gap [a,b).
theorem forcedCore (P : Finset ℕ) {a b i j s : ℕ}
    (u : i ≤ j) (v : j < n)
    (left : 0 < a → a-1 ∈ P) (right : b < n → b ∈ P)
    (holes : (((range n) \ (Ico a b)) \ P).card ≤ s)
    (touch : i<a ∨ b≤j) (long : i+s ≤ j) :
    ∃ p ∈ P, i ≤ p ∧ p ≤ j := by
  by_contra! none
  have whole : j<a ∨ b≤i := by
    rcases touch with x|y
    · have t := none (a-1) (left (by omega)) (by omega)
      omega
    have t := none b (right (by omega))
    by_cases h : i≤b
    · have := t h;omega
    omega
  have sub : Icc i j ⊆ ((range n) \ Ico a b) \ P := by
    intro z r
    obtain ⟨l,h⟩ := mem_Icc.mp r
    apply mem_sdiff.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩,fun hz => (none z hz l).not_ge h⟩
    rw [mem_Ico]
    omega
  have size := (card_le_card sub).trans holes
  rw [Nat.card_Icc] at size
  omega
#print axioms forcedCore
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
