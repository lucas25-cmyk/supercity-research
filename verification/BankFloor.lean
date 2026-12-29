import Triangle
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2500000

def InBank (A : Family4) (C : Finset ℕ) := ∀ a, A a → a ⊆ C

def inRight32 (A : Family4) : Prop := InBank A (Ico 80 112)

noncomputable def triRight (B C D : Family4) :=
  supportRight 32 B ∪ supportRight 32 C ∪ supportRight 32 D

/-- External finite input. Index 2 in the suffix is physical contact 83. -/
def WindowTable : Prop := ∀ A B C D : Family4, Graphic4 A B C D →
  inRight32 A → inRight32 B → inRight32 C → inRight32 D →
  21 ≤ (triRight B C D).card ∧ ((triRight B C D).card = 21 → 2 ∈ triRight B C D)

private theorem fourInside {R : Finset ℕ} (sub : R ⊆ install 1)
    (cc : costCover 112 6 13 4 R) :
    ∃ A B C D, (Eligible A ∧ Eligible B ∧ Eligible C ∧ Eligible D ∧ Seven4 A B C D)
      ∧ InBank A R ∧ InBank B R ∧ InBank C R ∧ InBank D R := by
  have hit : Axis 13 (hits 112 R) := by
    apply restrictAxis fullHit13
    rintro x y ⟨i,z,e⟩
    exact ⟨i,sub z,e⟩
  obtain ⟨M,⟨s,cov⟩,trees⟩ := (forbiddenCriterion hit).mp cc
  have g (i) (hi : i < 4) : Eligible (M i) := by
    refine ⟨fun a h => ⟨(s i hi a h).1.trans sub,(s i hi a h).2⟩,?_⟩
    apply restrictAxis (trees i hi)
    rintro x y ⟨v,q⟩
    refine ⟨v,fun a h e => q a h (e.trans ?_)⟩
    unfold needSet
    split
    · exact inter_subset_inter sub (Subset.refl _)
    · exact Subset.refl _
  have keep (i) (hi : i < 4) : InBank (M i) R := fun a h => (s i hi a h).1
  refine ⟨M 0,M 1,M 2,M 3,⟨g 0 (by decide),g 1 (by decide),g 2 (by decide),
    g 3 (by decide),?_⟩,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
    keep 3 (by decide)⟩
  intro a u b v c w d t
  by_contra q
  have stay := union_subset (union_subset (union_subset
    (s 0 (by decide) _ u).1 (s 1 (by decide) _ v).1)
    (s 2 (by decide) _ w).1) (s 3 (by decide) _ t).1
  obtain ⟨i,hi,h⟩ := cov _ (mem_filter.mpr ⟨mem_powerset.mpr
    ((stay.trans sub).trans (filter_subset _ _)),by omega⟩)
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact h a u (by intro x hx; simp [hx])
  · exact h b v (by intro x hx; simp [hx])
  · exact h c w (by intro x hx; simp [hx])
  exact h d t (by intro x hx; simp [hx])

private theorem insideSplit {a b c d e f : Prop}
    (x : a → b → d → False) (y : a → c → e → False)
    (z : b → c → f → False) (w : d → e → f → False)
    (u : ¬a → f) (v : ¬b → e) (t : ¬c → d) :
    (a ∧ b ∧ c) ∨ (a ∧ d ∧ e) ∨ (b ∧ d ∧ f) ∨ (c ∧ e ∧ f) := by
  classical
  grind only

theorem graphInside {R : Finset ℕ} (sub : R ⊆ install 1)
    (cc : costCover 112 6 13 4 R) (r : NoThree4) :
    ∃ A B C D, Graphic4 A B C D ∧ InBank A R ∧ InBank B R ∧ InBank C R ∧ InBank D R := by
  obtain ⟨A,B,C,D,⟨h,k,l,m,p⟩,i,j,s,z⟩ := fourInside sub cc
  have a : Simple4 A := ⟨h,p.pure h k l m r⟩
  have b : Simple4 B := ⟨k,p.ab.pure k h l m r⟩
  have c : Simple4 C := ⟨l,p.bc.ab.pure l h k m r⟩
  have d : Simple4 D := ⟨m,p.cd.bc.ab.pure m h k l r⟩
  have t := insideSplit (r h k l a.pairs b.pairs c.pairs) (r h k m a.pairs b.pairs d.pairs)
    (r h l m a.pairs c.pairs d.pairs) (r k l m b.pairs c.pairs d.pairs)
    (p.opposite h k l m) (p.bc.opposite h l k m) (p.cd.bc.opposite h m k l)
  rcases t with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact ⟨A,B,C,D,p.graph a b c d u v w r,i,j,s,z⟩
  · exact ⟨B,A,C,D,p.ab.graph b a c d u.flip v w r,j,i,s,z⟩
  · exact ⟨C,A,B,D,p.bc.ab.graph c a b d u.flip v.flip w r,s,i,j,z⟩
  exact ⟨D,A,B,C,p.cd.bc.ab.graph d a b c u.flip v.flip w.flip r,z,i,j,s⟩

theorem windowFloor (table : CliqueTable4) (wt : WindowTable)
    {R : Finset ℕ} (sub : R ⊆ Ico 80 112)
    (cc : costCover 112 6 13 4 R) :
    31 ≤ R.card ∧ (R.card = 31 → 82 ∈ R) := by
  classical
  have s : R ⊆ install 1 := by
    intro i h
    have a := sub h
    simp [install] at a ⊢
    omega
  have t := cliqueToTable table
  obtain ⟨A,B,C,D,g,a,b,c,d⟩ := graphInside s cc (tableNoThree t)
  have right {X : Family4} (i : InBank X R) : inRight32 X :=
    fun x h => (i x h).trans sub
  obtain ⟨n,early⟩ := wt A B C D g (right a) (right b) (right c) (right d)
  have q := (t A g.1.toEligible g.1.pairs).1
  let U := supportRight 32 A
  let V := triRight B C D
  have h : Disjoint U V := disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨supportBounds g.2.2.2.2.1,supportBounds g.2.2.2.2.2.1⟩,supportBounds g.2.2.2.2.2.2.1⟩
  have mem {X : Family4} (i : InBank X R) {x : ℕ} (p : x ∈ supportRight 32 X) :
      80+x ∈ R := by
    obtain ⟨_,e,he,xe⟩ := mem_filter.mp p
    exact i e he xe
  have stay {x : ℕ} (p : x ∈ V) : 80+x ∈ R := by
    rcases mem_union.mp p with e|e
    · exact (mem_union.mp e).elim (mem b) (mem c)
    · exact mem d e
  have fit : (U ∪ V).image (80+·) ⊆ R := by
    intro x p
    obtain ⟨y,r,rfl⟩ := mem_image.mp p
    exact (mem_union.mp r).elim (mem a) stay
  have bound := card_le_card fit
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),
      card_union_of_disjoint h] at bound
  change 10 ≤ U.card at q
  change 21 ≤ V.card at n
  refine ⟨by omega, fun e => ?_⟩
  exact stay (early (show V.card=21 by omega))

#print axioms graphInside
#print axioms windowFloor
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
