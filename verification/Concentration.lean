import Forbidden
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 1500000
/-- Directed representatives of a simple graph ordered by site number. -/
def inHalf (H : Finset (ℕ × ℕ)) (U V : Finset ℕ) : Prop :=
  ∀ e ∈ H, e.1 < e.2 ∧ ((e.1 ∈ U ∧ e.2 ∈ U) ∨ (e.1 ∈ V ∧ e.2 ∈ V))

theorem tenEach {U V : Finset ℕ} {H : Finset (ℕ × ℕ)} (u : U.card ≤ 5) (v : V.card ≤ 5)
    (shape : inHalf H U V) : H.card ≤ 20 := by
  let K := H.image Prod.swap
  have eq : K.card = H.card := card_image_of_injective _ (fun a b h =>
    by simpa using congrArg Prod.swap h)
  have dis : Disjoint H K := by
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨f,z,rfl⟩ := mem_image.mp b
    exact (Nat.lt_asymm (shape f z).1 (shape _ a).1)
  have sub : H ∪ K ⊆ U.offDiag ∪ V.offDiag := by
    intro e a
    rcases mem_union.mp a with h|h
    · obtain ⟨l,t⟩ := shape e h
      simp only [mem_union,mem_offDiag]
      grind
    obtain ⟨f,z,rfl⟩ := mem_image.mp h
    obtain ⟨l,t⟩ := shape f z
    simp only [mem_union,mem_offDiag,Prod.fst_swap,Prod.snd_swap]
    grind
  have small (X : Finset ℕ) (b : X.card ≤ 5) : X.offDiag.card ≤ 20 := by
    rw [offDiag_card]
    have := Nat.mul_le_mul_left X.card b
    omega
  have s := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis,eq] at s
  have := small U u
  have := small V v
  omega

/-- At most one side of the triangle can have at least 17 right sites.
The same lemma excludes a 15-site universe for three ten-site sides.
The numerical disjunction is the input established separately by the
finite search. It is not an assumption about the encoder. -/
theorem concentration {W X Y Z : Finset ℕ} {H : Finset (ℕ × ℕ)}
    (x : X ⊆ W) (y : Y ⊆ W) (z : Z ⊆ W)
    (a : W.card ≤ X.card+5) (b : W.card ≤ Y.card+5)
    (unique : ∀ i ∈ Z, i ∈ X → i ∉ Y)
    (edge : ∀ e ∈ H, e.1 < e.2 ∧ e.1 ∈ Z ∧ e.2 ∈ Z ∧
      (e.1 ∈ X → e.2 ∉ Y) ∧ (e.1 ∈ Y → e.2 ∉ X))
    (size : 24 ≤ H.card ∨ 17 ≤ Z.card) : False := by
  let U := W \ X
  let V := W \ Y
  have u : U.card ≤ 5 := by unfold U;rw [card_sdiff_of_subset x];omega
  have v : V.card ≤ 5 := by unfold V;rw [card_sdiff_of_subset y];omega
  have sub : Z ⊆ U ∪ V := by
    intro i h
    by_cases t : i ∈ X
    · exact mem_union_right _ (mem_sdiff.mpr ⟨z h,unique i h t⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨z h,t⟩)
  have small := (card_le_card sub).trans (card_union_le ..)
  have q : inHalf H U V := by
    intro e h
    obtain ⟨l,h₁,h₂,t,r⟩ := edge e h
    have q₁ := unique _ h₁
    have q₂ := unique _ h₂
    have w₁ := z h₁
    have w₂ := z h₂
    simp only [U,V,mem_sdiff]
    tauto
  have := tenEach u v q
  omega

/-- Counting ordered pairs. h counts double memberships. After accounting
for forbidden or repeated ordered pairs, 18 vertices leave at most 138
ordered edges, short of the required 144. -/
theorem unionNineteen (x y z h : ℤ) (a : 10 ≤ x) (b : 10 ≤ y) (c : 10 ≤ z)
    (room : 144 + h*(h-1) ≤ x*(x-1)+y*(y-1)+z*(z-1)) :
    19 ≤ x+y+z-h := by
  by_contra! sm
  have d : 0 ≤ h-(x+y+z-18) := by omega
  have t : 0 ≤ h+(x+y+z-18)-1 := by omega
  nlinarith [mul_nonneg d t,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]

#print axioms concentration
#print axioms unionNineteen
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
