import WindowPrice
namespace Audit.WindowPrice
open Finset

/-- The common upper bound used by the restricted tree tests. Any valid
    lower prices on the two partners can be used simultaneously. -/
theorem slotBound (a b c ha hb hc ab ac abc mb mc : ℤ)
    (single : a ≤ ha) (pair : a+b ≤ ha+hb-ab)
    (other : a+c ≤ ha+hc-ac) (total : a+b+c ≤ abc)
    (left : mb ≤ b) (right : mc ≤ c) :
    a ≤ min (min ha (abc-mb-mc)) (min (ha+hb-ab-mb) (ha+hc-ac-mc)) := by
  simp only [le_min_iff]
  omega

/-- Doubling the pair counts avoids division by two. After removing the
    forbidden cross-products, repeated pairs eliminate the remaining
    dependence on individual overlap sizes. -/
theorem capacityPolynomial (x y z a b c n : ℤ)
    (count : a+b+c = x+y+z-n) :
    x*(x-1)+y*(y-1)+z*(z-1) - 2*(a*b+b*c+c*a) -
    (a*(a-1)+b*(b-1)+c*(c-1)) =
    x*(x-1)+y*(y-1)+z*(z-1) - (x+y+z-n)*(x+y+z-n-1) := by
  rw [← count]
  ring

theorem twentyTwoPolynomial (i j k : ℤ) :
    (10+i)*(9+i)+(10+j)*(9+j)+(10+k)*(9+k) -
    (8+i+j+k)*(7+i+j+k) = 2*(107+2*(i+j+k)-i*j-j*k-k*i) := by ring

/-- A ten-set contained in the window must share at least four
    sites with each partner. The same holds for a nine-site part of
    a ten-set in a window containing only fourteen union sites. -/
theorem fourShared {X Y W : Finset ℕ} (x : X ⊆ W) (y : Y ⊆ W)
    (core : 9 ≤ Y.card) (size : W.card ≤ X.card+5) :
    4 ≤ (X ∩ Y).card := by
  have u := card_le_card (union_subset x y)
  have v := card_union_add_card_inter X Y
  omega

/-- A ten-site color in either of the above situations cannot cost 30.
    For a ten-set meeting the tail, two universal sites are private,
    so exactly four go to each partner. -/
theorem tenSplit (a b p e : ℤ) (x : 4 ≤ a) (y : 4 ≤ b)
    (slots : e ≤ 45-a*b) (count : a+b+p=10) :
    e ≤ 29 ∧ (2 ≤ p → a=4 ∧ b=4 ∧ p=2) := by
  have h : 16 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
  omega

theorem splitPartnerCap (s t x y z : ℤ) (a : 2 ≤ s) (b : 2 ≤ t) (c : s ≤ 7) (d : t ≤ 7)
    (X : 25 ≤ x) (Y : 25 ≤ y) (Z : 25 ≤ z)
    (room : x+y+z ≤ 107+2*(s+t-2)-(s-1)*(t-1)) : y ≤ 65 ∧ z ≤ 65 := by
  have h : x+y+z ≤ 115 := by
    by_cases ps : s=2
    · subst s
      linarith
    by_cases pt : t=2
    · subst t
      linarith
    have u : 0 ≤ s-3 := by omega
    have v : 0 ≤ t-3 := by omega
    nlinarith [mul_nonneg u v]
  omega

/-- When all sizes are at least eleven, omitting the two early
    edges in all three colors limits every individual cost to 50. -/
theorem normalCap (i j k x y z : ℤ) (a : 1 ≤ i) (b : 1 ≤ j) (c : 1 ≤ k)
    (X : 30 ≤ x) (Y : 30 ≤ y) (Z : 30 ≤ z)
    (room : x+y+z ≤ 107+2*(i+j+k)-i*j-j*k-k*i) :
    x ≤ 50 ∧ y ≤ 50 ∧ z ≤ 50 := by
  have h : x+y+z ≤ 110 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
      mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr a)]
  omega

#print axioms slotBound
#print axioms capacityPolynomial
#print axioms twentyTwoPolynomial
#print axioms fourShared
#print axioms tenSplit
#print axioms splitPartnerCap
#print axioms normalCap
end Audit.WindowPrice
