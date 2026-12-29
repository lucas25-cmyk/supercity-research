import SlotCap

namespace Audit.WindowPrice
open Finset
variable {α : Type} [DecidableEq α]

/-- Charge a site once to each participating color, and once more
    to its only color if it is private. -/
def load (X Y Z : Finset α) : ℕ := X.card + (X \ (Y ∪ Z)).card

theorem split_count (X Y Z : Finset α) (ht : Disjoint (X ∩ Y) Z) :
    X.card = (X \ (Y ∪ Z)).card + (X ∩ Y).card + (X ∩ Z).card := by
  have d : Disjoint (X ∩ Y) (X ∩ Z) := ht.mono_right inter_subset_right
  have h := card_sdiff_add_card_inter X (Y ∪ Z)
  rw [inter_union_distrib_left,card_union_of_disjoint d] at h
  omega

theorem total_load (X Y Z : Finset α) (ht : Disjoint (X ∩ Y) Z) :
    load X Y Z + load Y Z X + load Z X Y = 2 * (X ∪ Y ∪ Z).card := by
  have a := split_count X Y Z ht
  have t : Disjoint (Y ∩ Z) X := by
    rw [disjoint_left] at *
    exact fun i h k => ht (mem_inter.mpr ⟨k,(mem_inter.mp h).1⟩) (mem_inter.mp h).2
  have r : Disjoint (Z ∩ X) Y := by
    rw [disjoint_left] at *
    exact fun i h k => ht (mem_inter.mpr ⟨(mem_inter.mp h).2,k⟩) (mem_inter.mp h).1
  have b := split_count Y Z X t
  have c := split_count Z X Y r
  have v := card_union_add_card_inter X Y
  have w := card_union_add_card_inter (X ∪ Y) Z
  have d : Disjoint (X ∩ Z) (Y ∩ Z) := by
    rw [inter_comm X Z]
    exact r.mono_right inter_subset_left
  rw [union_inter_distrib_right,card_union_of_disjoint d] at w
  rw [inter_comm Y X] at b
  rw [inter_comm Z X,inter_comm Z Y] at c
  unfold load
  omega

def smallRole (k p : ℕ) : Prop :=
  (k = 9 ∧ p = 0) ∨ (k = 9 ∧ p = 1) ∨ (k = 10 ∧ p = 0)

/-- A pair of low-load colors can always be selected jointly.
    The same pair cannot both have large edge demands. -/
theorem twoRoles (x y z p q r c a b e B : ℕ)
    (hx : 9 ≤ x) (hy : 9 ≤ y) (hz : 9 ≤ z)
    (lim : c ≤ 15) (occ : x+p+(y+q)+(z+r) = 2*c)
    (ha : 24 ≤ a) (hb : 24 ≤ b) (he : 24 ≤ e)
    (room : a+b+e ≤ B) :
    (smallRole x p ∧ smallRole y q ∧ 2*min a b + 24 ≤ B) ∨
    (smallRole x p ∧ smallRole z r ∧ 2*min a e + 24 ≤ B) ∨
    (smallRole y q ∧ smallRole z r ∧ 2*min b e + 24 ≤ B) := by
  have small : ∀ i j : ℕ, 9 ≤ i → i+j ≤ 10 → smallRole i j := by
    unfold smallRole
    omega
  by_cases s : 10 < x+p
  · right
    right
    exact ⟨small _ _ hy (by omega),small _ _ hz (by omega),by omega⟩
  by_cases t : 10 < y+q
  · right
    left
    exact ⟨small _ _ hx (by omega),small _ _ hz (by omega),by omega⟩
  left
  exact ⟨small _ _ hx (by omega),small _ _ hy (by omega),by omega⟩

theorem fourteenRoles (x y z p q r : ℕ)
    (hx : 9 ≤ x) (hy : 9 ≤ y) (hz : 9 ≤ z)
    (occ : x+p+(y+q)+(z+r) = 28)
    (ord : x+p ≤ y+q) (ord' : y+q ≤ z+r) :
    x=9 ∧ y=9 ∧ p=0 ∧ q=0 ∧ ((z=9 ∧ r=1) ∨ (z=10 ∧ r=0)) := by
  omega

theorem caps21 (a b e : ℕ)
    (ha : 25 ≤ a) (hb : 25 ≤ b) (he : 24 ≤ e)
    (room : a+b+e ≤ 99) :
    min a b ≤ 37 ∧ max a b ≤ 50 ∧ e ≤ 49 ∧
    (46 < max a b → min a b < 30 ∧ e < 30) := by omega

theorem caps22 (a b e : ℕ)
    (ha : 25 ≤ a) (hb : 25 ≤ b) (he : 24 ≤ e)
    (room : a+b+e ≤ 110) :
    min a b ≤ 43 ∧ max a b ≤ 61 ∧ e ≤ 60 := by omega

#print axioms split_count
#print axioms total_load
#print axioms twoRoles
#print axioms fourteenRoles
#print axioms caps21
#print axioms caps22
end Audit.WindowPrice
