import CoreLoad
namespace Audit.WindowPrice
set_option maxHeartbeats 1000000

/-- On a 21-site union, surplus contacts cost one edge apiece
    before the three interaction terms are deducted. -/
theorem surplus21 (i j k : ℤ) :
    (11+i)*(10+i)+(11+j)*(10+j)+(11+k)*(10+k)-
    (12+i+j+k)*(11+i+j+k) =
    2*(99-i-j-k-i*j-j*k-k*i) := by ring

theorem charge21 (i j k a b c : ℕ)
    (room : a+b+c+i+j+k+i*j+j*k+k*i ≤ 99) :
    a+i + (b+j) + (c+k) ≤ 99 := by omega

/-- The two nine-site roles each have a 4 by 5 forbidden rectangle.
    The third role cannot attain cost 24 with only eleven sites. -/
theorem firstPivot (i j k a b c : ℕ)
    (room : a+b+c+i+j+k+i*j+j*k+k*i ≤ 99)
    (one : i=0 → a+4*5 ≤ 55) (two : j=0 → b+4*5 ≤ 55)
    (third : 24 ≤ c) (eq : c=24 → k≠0) :
    a ≤ 35 ∨ b ≤ 35 := by
  by_contra h
  have hi : 1 ≤ i := by omega
  have hj : 1 ≤ j := by omega
  have : 1 ≤ i*j := Nat.mul_pos hi hj
  omega

/-- With all three loads ten there is a pivot costing at most 33
    including the surplus charge. If a load is nine, a threshold of
    40 there leaves only 34 at another small role when the test fails. -/
def Pivot (x a : ℕ) : Prop := (x=9 ∧ a≤40) ∨ (x=10 ∧ a≤34)

theorem nextPivot (x y z a b c : ℕ)
    (hx : 9 ≤ x) (hy : 9 ≤ y) (hz : 9 ≤ z)
    (total : x+y+z=30) (room : a+b+c ≤ 99)
    (ha : 24 ≤ a) (hb : 24 ≤ b) (hc : 24 ≤ c) :
    (x=9 ∧ a≤40) ∨ (y=9 ∧ b≤40) ∨ (z=9 ∧ c≤40) ∨
    (x=10 ∧ y=10 ∧ z=10 ∧ (a≤33 ∨ b≤33 ∨ c≤33)) ∨
    (x=10 ∧ a≤34 ∧ ((y=9 ∧ 41≤b) ∨ (z=9 ∧ 41≤c))) ∨
    (y=10 ∧ b≤34 ∧ ((z=9 ∧ 41≤c) ∨ (x=9 ∧ 41≤a))) ∨
    (z=10 ∧ c≤34 ∧ ((x=9 ∧ 41≤a) ∨ (y=9 ∧ 41≤b))) := by omega

theorem shares (k p d e c j l : ℕ) (role : k=p+d+e)
    (size : c=15) (low : 9 ≤ k) (sm : k+p≤10)
    (u : 9≤j) (v : 9≤l) (left : j+k ≤ c+d) (right : l+k ≤ c+e) :
    (k=9 ∧ p=0 ∧ ((min d e=3 ∧ max d e=6) ∨ (min d e=4 ∧ max d e=5))) ∨
    (k=9 ∧ p=1 ∧ ((min d e=3 ∧ max d e=5) ∨ (min d e=4 ∧ max d e=4))) ∨
    (k=10 ∧ p=0 ∧ ((min d e=4 ∧ max d e=6) ∨ (min d e=5 ∧ max d e=5))) := by omega

open Finset
variable {α : Type} [DecidableEq α]

theorem omission (W X Y Z : Finset α)
    (sub : Z ⊆ W) (ht : Disjoint (X ∩ Y) Z) : Z ⊆ W \ (X ∩ Y) :=
  fun _ hi => mem_sdiff.mpr ⟨sub hi, fun h => disjoint_left.mp ht h hi⟩

/-- From a pivot and its two named groups, the only unknown
    sites of its partners are the two sets of private sites. -/
theorem recover (X Y Z : Finset α) :
    Y = (((X ∪ Y ∪ Z) \ X) \ (Z \ (X ∪ Y))) ∪ (X ∩ Y) := by
  ext w
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

theorem cheapPair (a b c : ℕ) (ab : a≤b) (bc : b≤c)
    (room : a+b+c≤99) : a≤33 ∧ 2*b+a≤99 := by omega

#print axioms surplus21
#print axioms charge21
#print axioms firstPivot
#print axioms nextPivot
#print axioms shares
#print axioms omission
#print axioms recover
#print axioms cheapPair
end Audit.WindowPrice
