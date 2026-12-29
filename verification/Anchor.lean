import Exact31
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset

/-- Additional external input. No 22-site union avoiding 83 survives.
    The earlier WindowTable covers smaller unions. -/
def Anchor22 : Prop := ∀ A B C D : Family4, Graphic4 A B C D →
  inRight32 A → inRight32 B → inRight32 C → inRight32 D →
  (triRight B C D).card = 22 → 2 ∈ triRight B C D

theorem forcedRole (ct : CliqueTable4) (wt : WindowTable) (at22 : Anchor22)
    {A B C D : Family4} (g : Graphic4 A B C D)
    (a : inRight32 A) (b : inRight32 B) (c : inRight32 C) (d : inRight32 D) :
    ((triRight B C D).card = 21 ∨ (triRight B C D).card = 22) ∧
    (∀ e, A e → 82 ∉ e) ∧ (∃ e, (B e ∨ C e ∨ D e) ∧ 82 ∈ e) := by
  classical
  let U := supportRight 32 A
  let V := triRight B C D
  have h : Disjoint U V := disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨supportBounds g.2.2.2.2.1,supportBounds g.2.2.2.2.2.1⟩,supportBounds g.2.2.2.2.2.2.1⟩
  have incl : U ∪ V ⊆ range 32 := by
    unfold V U triRight
    exact union_subset (filter_subset _ _) (union_subset (union_subset
      (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  have k := card_le_card incl
  rw [card_union_of_disjoint h,card_range] at k
  obtain ⟨n,early⟩ := wt A B C D g a b c d
  have q := (cliqueToTable ct A g.1.toEligible g.1.pairs).1
  change 10 ≤ U.card at q
  change 21 ≤ V.card at n
  have sizes : V.card=21 ∨ V.card=22 := by omega
  have found : 2 ∈ V := sizes.elim early (at22 A B C D g a b c d)
  refine ⟨sizes,?_,?_⟩
  · intro e r p
    exact disjoint_left.mp h (show 2 ∈ U from
      mem_filter.mpr ⟨by decide,e,r,p⟩) found
  rcases mem_union.mp found with l|r
  · rcases mem_union.mp l with x|x
    · obtain ⟨_,e,r,p⟩ := mem_filter.mp x
      exact ⟨e,.inl r,p⟩
    · obtain ⟨_,e,r,p⟩ := mem_filter.mp x
      exact ⟨e,.inr (.inl r),p⟩
  · obtain ⟨_,e,t,p⟩ := mem_filter.mp r
    exact ⟨e,.inr (.inr t),p⟩

theorem bankAnchor (ct : CliqueTable4) (wt : WindowTable) (at22 : Anchor22)
    {R : Finset ℕ} (sub : R ⊆ Ico 80 112) (cc : costCover 112 6 13 4 R) :
    31 ≤ R.card ∧ 82 ∈ R ∧
    ∃ A B C D, Graphic4 A B C D ∧ InBank A R ∧ InBank B R ∧ InBank C R ∧ InBank D R ∧
      (∀ e, A e → 82 ∉ e) ∧ (∃ e, (B e ∨ C e ∨ D e) ∧ 82 ∈ e) := by
  have s : R ⊆ install 1 := by
    intro i h
    have a := sub h
    simp [install] at a ⊢
    omega
  obtain ⟨A,B,C,D,g,a,b,c,d⟩ := graphInside s cc (tableNoThree (cliqueToTable ct))
  have right {X : Family4} (i : InBank X R) : inRight32 X :=
    fun x h => (i x h).trans sub
  have t := (forcedRole ct wt at22 g (right a) (right b) (right c) (right d)).2
  refine ⟨(windowFloor ct wt sub cc).1,?_,A,B,C,D,g,a,b,c,d,t⟩
  obtain ⟨e,(k|k|k),r⟩ := t.2
  · exact b e k r
  · exact c e k r
  · exact d e k r

#print axioms forcedRole
#print axioms bankAnchor
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
