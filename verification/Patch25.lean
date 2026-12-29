import Patch25Trees
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 62000000
set_option maxRecDepth 8192
def endpoints25 (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}
theorem size25 : bank25.card = 25 := by decide +kernel
theorem inside25 : bank25 ⊆ install 1 := by decide +kernel
theorem listed25 : ∀ w ∈ List.range 5, ∀ e ∈ cases25 w,
    endpoints25 e ⊆ bank25 := by decide +kernel
def credit25 (a : Finset ℕ) := if a = ∅ then 0 else 1
def X25 : Finset ℕ := {86,87,89,90,91,97,98,99,101,102}
def Xopts : ℕ → List (Finset ℕ)
  | 0 => [∅, {86,101}, {86,102}, {87,97}, {97,101}]
  | 1 => [∅, {91,98}]
  | 2 => [∅, {91,99}, {98,99}]
  | _ => []
def Y25 : Finset ℕ := {81,82,92,93,94,95,96,100,103,104}
def Yopts : ℕ → List (Finset ℕ)
  | 0 => [∅, {81,92}, {81,93}, {81,94}, {81,95}, {81,96}, {81,100}, {82,92}, {82,93}, {82,94}, {82,95}, {82,96}, {82,100}, {93,94}, {93,96}, {93,100}, {94,96}, {94,100}, {95,100}]
  | 1 => [∅, {92,95}]
  | 2 => [∅]
  | _ => []
def Z25 : Finset ℕ := {0,1,2,3,4}
def Zopts : ℕ → List (Finset ℕ)
  | 0 => [∅, {0,0}]
  | 1 => [∅, {1,1}, {2,2}]
  | 2 => [∅, {3,3}, {4,4}]
  | _ => []

theorem sep25 : Disjoint X25 Y25 ∧ Disjoint (X25 ∪ Y25) Z25 := by decide +kernel
theorem projections25 : ∀ w ∈ [0,1,2], ∀ e ∈ cases25 w,
    let a := endpoints25 e ∩ X25
    let b := endpoints25 e ∩ Y25
    let c := endpoints25 e ∩ Z25
    a ∈ Xopts w ∧ b ∈ Yopts w ∧ c ∈ Zopts w ∧
      credit25 a + credit25 b + credit25 c = 1 := by decide +kernel

theorem priceX25 : ∀ a ∈ Xopts 0, ∀ b ∈ Xopts 1, ∀ c ∈ Xopts 2,
    ∀ v ∈ cases25 3,
    let L := endpoints25 v ∪ a ∪ b ∪ c
    2 + credit25 a + credit25 b + credit25 c ≤ L.card ∧ L ⊆ X25 := by
  decide +kernel

theorem priceY25 : ∀ a ∈ Yopts 0, ∀ b ∈ Yopts 1, ∀ c ∈ Yopts 2,
    ∀ v ∈ cases25 4,
    let L := endpoints25 v ∪ a ∪ b ∪ c
    2 + credit25 a + credit25 b + credit25 c ≤ L.card ∧ L ⊆ Y25 := by
  decide +kernel

theorem priceZ25 : ∀ a ∈ Zopts 0, ∀ b ∈ Zopts 1, ∀ c ∈ Zopts 2,
    let L := a ∪ b ∪ c
    0 + credit25 a + credit25 b + credit25 c ≤ L.card ∧ L ⊆ Z25 := by
  decide +kernel

def banned25 (w : ℕ) (T : Finset ℕ) := ∃ e ∈ cases25 w, T = endpoints25 e

theorem coverage25 : forbids 112 6 5 bank25 banned25 := by
  refine ⟨?_,?_⟩
  · rintro w h _ ⟨e,m,rfl⟩
    exact ⟨listed25 w (List.mem_range.mpr h) e m,
      (card_insert_le ..).trans (by simp)⟩
  intro D hd
  by_contra no
  have bad (w : ℕ) (h : w<5) : ∃ e ∈ cases25 w, endpoints25 e ⊆ D := by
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
  obtain ⟨a₁,a₂,a₃,ca⟩ := projections25 0 (by simp) a u
  obtain ⟨b₁,b₂,b₃,cb⟩ := projections25 1 (by simp) b v
  obtain ⟨c₁,c₂,c₃,cc⟩ := projections25 2 (by simp) c w
  have x := priceX25 _ a₁ _ b₁ _ c₁ d l
  have y := priceY25 _ a₂ _ b₂ _ c₂ e m
  have z := priceZ25 _ a₃ _ b₃ _ c₃
  have incl (P : Finset ℕ) : endpoints25 a ∩ P ⊆ D ∧ endpoints25 b ∩ P ⊆ D ∧
      endpoints25 c ∩ P ⊆ D :=
    ⟨inter_subset_left.trans s,inter_subset_left.trans t,inter_subset_left.trans r⟩
  have ix := incl X25
  have iy := incl Y25
  have iz := incl Z25
  have h := card_le_card (union_subset (union_subset
    (union_subset (union_subset (union_subset p ix.1) ix.2.1) ix.2.2)
    (union_subset (union_subset (union_subset q iy.1) iy.2.1) iy.2.2))
    (union_subset (union_subset iz.1 iz.2.1) iz.2.2))
  rw [card_union_of_disjoint (Disjoint.mono (union_subset_union x.2 y.2) z.2 sep25.2),
      card_union_of_disjoint (Disjoint.mono x.2 y.2 sep25.1)] at h
  have hx := x.1
  have hy := y.1
  have hz := z.1
  have := (mem_filter.mp hd).2
  omega

theorem treeRegion25 (w : ℕ)
    (tree : Axis 13 (checkedRegion (retain25 w) 0 113 0 113)) :
    Axis 13 (regionOf 112 bank25 (banned25 w)) := by
  apply restrictAxis tree
  rintro x y ⟨h,f⟩
  unfold worlds at h
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  simp only [retain25,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  rcases h with t|e
  · right
    refine ⟨t,?_⟩
    intro a u bad
    apply f (endpoints25 a) ⟨a,u,rfl⟩
    rw [needSet,if_pos t]
    have r : endpoints25 a ⊆ {x,112-1-y} := by
      simp only [endpoints25,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at bad
      exact bad
    by_cases hw : w<5
    · exact subset_inter (listed25 w (List.mem_range.mpr hw) a u) r
    have empty : cases25 w = [] := by
      match w with
      | 0 | 1 | 2 | 3 | 4 => omega
      | _+5 => rfl
    simp [empty] at u
  exact Or.inl e

#print axioms size25
#print axioms coverage25
#print axioms treeRegion25


theorem report25 : costCover 112 6 13 5 bank25 := by
  have hit : Axis 13 (hits 112 bank25) := by
    apply restrictAxis fullHit13
    rintro x y ⟨i,u,z⟩
    exact ⟨i,inside25 u,z⟩
  refine (forbiddenCriterion hit).mpr ⟨banned25,coverage25,?_⟩
  intro w hw
  apply treeRegion25
  have : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact patch25_0Tree
  · exact patch25_1Tree
  · exact patch25_2Tree
  · exact patch25_3Tree
  exact patch25_4Tree

#print axioms report25
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice

