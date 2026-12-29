import Obstruction
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n h k b : ℕ} {C P V M : Finset ℕ} {L : Finset (Finset ℕ)}

-- A catalogue has no outside wiring. Correctness is required of used entries.
def Covers (n h b : ℕ) (C : Finset ℕ) (L : Finset (Finset ℕ)) : Prop :=
  ∀ D : Finset ℕ, D.card ≤ b → ∃ Q ∈ L, Q ⊆ C \ D ∧ wired n h Q

theorem inventoryBound (sub : C ⊆ range n) (pos : 0 < k)
    (floorK : ∀ Q ⊆ range n, wired n h Q → k ≤ Q.card)
    (cov : Covers n h b C L) : k+b ≤ C.card := by
  obtain ⟨D,inC,size⟩ := exists_subset_card_eq (show min b C.card ≤ C.card from min_le_right ..)
  obtain ⟨Q,_,q,w⟩ := cov D (by omega)
  have t := (floorK Q ((q.trans sdiff_subset).trans sub) w).trans (card_le_card q)
  rw [card_sdiff_of_subset inC] at t
  omega

theorem exactCatalogue (sub : C ⊆ range n) (size : C.card = k+b)
    (floorK : ∀ Q ⊆ range n, wired n h Q → k ≤ Q.card) :
    Covers n h b C L ↔ ∀ Q ∈ C.powersetCard k, Q ∈ L ∧ wired n h Q := by
  constructor
  · intro cov Q q
    obtain ⟨u,v⟩ := mem_powersetCard.mp q
    have g : (C \ Q).card ≤ b := by rw [card_sdiff_of_subset u];omega
    obtain ⟨T,t,e,w⟩ := cov (C \ Q) g
    have z : T ⊆ Q := by
      intro a r
      obtain ⟨aC,m⟩ := mem_sdiff.mp (e r)
      by_contra no
      exact m (mem_sdiff.mpr ⟨aC,no⟩)
    have f := floorK T ((z.trans u).trans sub) w
    have eq := eq_of_subset_of_card_le z (by omega)
    exact eq ▸ And.intro t w
  · intro every D small
    have e : k ≤ (C \ D).card := by
      have x := card_le_card (show C ⊆ (C \ D) ∪ D by
        intro a g
        by_cases i : a ∈ D
        · exact mem_union_right _ i
        exact mem_union_left _ (mem_sdiff.mpr ⟨g,i⟩))
      have y := card_union_le (C \ D) D
      omega
    obtain ⟨Q,q,w⟩ := exists_subset_card_eq e
    obtain ⟨t,r⟩ := every Q (mem_powersetCard.mpr ⟨q.trans sdiff_subset,w⟩)
    exact ⟨Q,t,q,r⟩

theorem catalogueSize (sub : C ⊆ range n) (size : C.card = k+b)
    (floorK : ∀ Q ⊆ range n, wired n h Q → k ≤ Q.card)
    (cov : Covers n h b C L) : (k+b).choose k ≤ L.card := by
  have e : C.powersetCard k ⊆ L := fun Q q => ((exactCatalogue sub size floorK).mp cov Q q).1
  simpa [card_powersetCard,size] using card_le_card e

theorem inventoryWitness (sub : C ⊆ range n) (size : C.card = k+b)
    (floorK : ∀ Q ⊆ range n, wired n h Q → k ≤ Q.card)
    (hit : Axis h (hits n C)) (miss : Axis h (worlds (n-k))) :
    Covers n h b C (C.powersetCard k) := by
  apply (exactCatalogue sub size floorK).mpr
  intro Q q
  obtain ⟨u,v⟩ := mem_powersetCard.mp q
  exact ⟨q,(trimIff sub hit u).mpr (by rw [v];exact miss)⟩

-- All size-k completions between M and V must hit this region.
def coreRegion (n k : ℕ) (M V : Finset ℕ) : Region := fun x y =>
  hits n M x y ∨ (V.filter fun i => x ≤ i ∧ i+y < n).card > V.card-k

theorem reserveCore (mandatory : M ⊆ P) (free : P ⊆ V) (size : P.card = k)
    (hit : Axis h (hits n P)) : Axis h (coreRegion n k M V) := by
  apply restrictAxis hit
  rintro x y (⟨i,j,z⟩ | large)
  · exact ⟨i,mandatory j,z⟩
  by_contra none
  have e : (V.filter fun i => x ≤ i ∧ i+y < n) ⊆ V \ P := by
    intro a u
    obtain ⟨q,r⟩ := mem_filter.mp u
    exact mem_sdiff.mpr ⟨q,fun f => none ⟨a,f,r⟩⟩
  have small := card_le_card e
  rw [card_sdiff_of_subset free,size] at small
  exact Nat.not_lt.mpr small large

#print axioms inventoryBound
#print axioms exactCatalogue
#print axioms catalogueSize
#print axioms inventoryWitness
#print axioms reserveCore
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
