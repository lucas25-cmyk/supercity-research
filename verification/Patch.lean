import PatchTrees
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
def endpoints26 (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}
def left26 : Finset ℕ := ([0,1,2,3,84,86,87,90,91,92,97,98,99,100] : List ℕ).toFinset
def right26 : Finset ℕ := ([4,5,80,82,88,89,93,94,95,96,103,104] : List ℕ).toFinset

theorem size26 : bank26.card = 26 := by decide +kernel
theorem inside26 : bank26 ⊆ install 1 := by decide +kernel
theorem split26 : Disjoint left26 right26 := by decide +kernel
theorem listed26 : ∀ w ∈ List.range 5, ∀ e ∈ cases26 w,
    endpoints26 e ⊆ bank26 := by decide +kernel
theorem fourBlock26 : ∀ a ∈ cases26 0, ∀ b ∈ cases26 1, ∀ c ∈ cases26 3,
    let T := endpoints26 a ∪ endpoints26 b ∪ endpoints26 c
    4 ≤ T.card ∧ T ⊆ left26 := by decide +kernel
theorem threeBlock26 : ∀ a ∈ cases26 2, ∀ b ∈ cases26 4,
    let T := endpoints26 a ∪ endpoints26 b
    3 ≤ T.card ∧ T ⊆ right26 := by decide +kernel

def banned26 (w : ℕ) (T : Finset ℕ) := ∃ e ∈ cases26 w, T = endpoints26 e

theorem coverage26 : forbids 112 6 5 bank26 banned26 := by
  refine ⟨?_,?_⟩
  · rintro w h _ ⟨e,m,rfl⟩
    exact ⟨listed26 w (List.mem_range.mpr h) e m,
      (card_insert_le ..).trans (by simp)⟩
  intro D hd
  by_contra no
  have bad (w : ℕ) (h : w<5) : ∃ e ∈ cases26 w, endpoints26 e ⊆ D := by
    by_contra none
    apply no
    refine ⟨w,h,?_⟩
    rintro _ ⟨e,m,rfl⟩ t
    exact none ⟨e,m,t⟩
  obtain ⟨a,u,s⟩ := bad 0 (by decide)
  obtain ⟨b,v,t⟩ := bad 1 (by decide)
  obtain ⟨c,w,r⟩ := bad 2 (by decide)
  obtain ⟨d,l,p⟩ := bad 3 (by decide)
  obtain ⟨e,m,q⟩ := bad 4 (by decide)
  have x := fourBlock26 a u b v d l
  have y := threeBlock26 c w e m
  have n := card_le_card (union_subset (union_subset (union_subset s t) p) (union_subset r q))
  rw [card_union_of_disjoint (Disjoint.mono x.2 y.2 split26)] at n
  exact Nat.not_succ_le_self 6 (((Nat.add_le_add x.1 y.1).trans n).trans (mem_filter.mp hd).2)

theorem treeRegion26 (w : ℕ)
    (tree : Axis 13 (checkedRegion (retain26 w) 0 113 0 113)) :
    Axis 13 (regionOf 112 bank26 (banned26 w)) := by
  apply restrictAxis tree
  rintro x y ⟨h,f⟩
  unfold worlds at h
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  simp only [retain26,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  rcases h with t|e
  · right
    refine ⟨t,?_⟩
    intro a u bad
    apply f (endpoints26 a) ⟨a,u,rfl⟩
    rw [needSet,if_pos t]
    have r : endpoints26 a ⊆ {x,112-1-y} := by
      simp only [endpoints26,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at bad
      exact bad
    by_cases hw : w<5
    · exact subset_inter (listed26 w (List.mem_range.mpr hw) a u) r
    have empty : cases26 w = [] := by
      match w with
      | 0 | 1 | 2 | 3 | 4 => omega
      | _+5 => rfl
    simp [empty] at u
  exact Or.inl e

#print axioms size26
#print axioms coverage26
#print axioms treeRegion26


theorem patchFive : costCover 112 6 13 5 bank26 := by
  have hit : Axis 13 (hits 112 bank26) := by
    apply restrictAxis fullHit13
    rintro x y ⟨i,u,z⟩
    exact ⟨i,inside26 u,z⟩
  refine (forbiddenCriterion hit).mpr ⟨banned26,coverage26,?_⟩
  intro w hw
  apply treeRegion26
  have : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact patch0Tree
  · exact patch1Tree
  · exact patch2Tree
  · exact patch3Tree
  exact patch4Tree

#print axioms patchFive
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice

