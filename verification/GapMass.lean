import Sharing
import Mathlib.Data.Finset.Prod
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2600000
variable {n d t : ℕ} {A : Region} {C : Finset ℕ}

theorem axisCap (t : Axis d A) (s : Finset (ℕ × ℕ)) (h : ∀ z ∈ s, A z.1 z.2) :
    s.card ≤ 2^d := by
  induction t generalizing s with
  | leaf w =>
    have l : s.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have v := w _ _ _ _ (h _ ha) (h _ hb)
      exact Prod.ext v.1 v.2
    exact l.trans (Nat.one_le_pow _ _ (by decide))
  | row p _ _ L R =>
    let f := fun z : ℕ × ℕ => z.1 < p
    have v := L (s.filter f) (by
      intro z h'
      obtain ⟨hz,e⟩ := mem_filter.mp h'
      exact ⟨h _ hz,e⟩)
    have w := R (s.filter fun z => ¬ f z) (by
      intro z h'
      obtain ⟨hz,e⟩ := mem_filter.mp h'
      exact ⟨h _ hz,le_of_not_gt e⟩)
    rw [← s.filter_card_add_filter_neg_card_eq_card f,pow_succ,mul_two]
    exact Nat.add_le_add v w
  | col p _ _ L R =>
    let f := fun z : ℕ × ℕ => z.2 < p
    have v := L (s.filter f) (by
      intro z h'
      obtain ⟨hz,e⟩ := mem_filter.mp h'
      exact ⟨h _ hz,e⟩)
    have w := R (s.filter fun z => ¬ f z) (by
      intro z h'
      obtain ⟨hz,e⟩ := mem_filter.mp h'
      exact ⟨h _ hz,le_of_not_gt e⟩)
    rw [← s.filter_card_add_filter_neg_card_eq_card f,pow_succ,mul_two]
    exact Nat.add_le_add v w

def stamp (C : Finset ℕ) (i : ℕ) := (C.filter fun p => p ≤ i).card
def gap (n : ℕ) (C : Finset ℕ) (k : ℕ) :=
  ((range n) \ C).filter fun i => stamp C i = k
def keys (n : ℕ) (C : Finset ℕ) := ((range n) \ C).image (stamp C)

theorem gapTotal (n : ℕ) (C : Finset ℕ) :
    ∑ k ∈ keys n C, (gap n C k).card = ((range n) \ C).card := by
  exact (card_eq_sum_card_fiberwise (f:=stamp C)
    (t:=keys n C) (s:=range n \ C) (fun i e => mem_image_of_mem _ e)).symm

theorem gapSide {k p : ℕ} (x : p ∈ C) :
    (∀ i ∈ gap n C k, i<p) ∨ (∀ i ∈ gap n C k, p<i) := by
  by_cases u : stamp C p ≤ k
  · right
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    by_contra! h
    have ip : i≠p := fun v => (mem_sdiff.mp e).2 (v.symm ▸ x)
    have lt : stamp C i < stamp C p := by
      apply card_lt_card
      constructor
      · exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h⟩
      · intro sub
        have := (mem_filter.mp (sub (mem_filter.mpr ⟨x,le_rfl⟩))).2
        omega
    omega
  left
  intro i hi
  have f := (mem_filter.mp hi).2
  by_contra! h
  have le : stamp C p ≤ stamp C i := card_le_card fun a ha =>
    mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h⟩
  omega

theorem gapMass (sub : C ⊆ range n) (ne : C.Nonempty) (tree : Axis d (hits n C)) :
    n*n < 2*2^d + ∑ k ∈ keys n C, (gap n C k).card*(gap n C k).card := by
  classical
  let S := (range n) ×ˢ (range n)
  let H := S.filter fun z => hits n C z.1 (n-1-z.2)
  let G := (keys n C).biUnion fun k => gap n C k ×ˢ gap n C k
  have upper : H.card ≤ 2^d := by
    let f := fun z : ℕ × ℕ => (z.1,n-1-z.2)
    have inj : Set.InjOn f ↑H := by
      intro a u b v q
      have i := mem_range.mp (mem_product.mp (mem_filter.mp u).1).2
      have j := mem_range.mp (mem_product.mp (mem_filter.mp v).1).2
      simp only [f,Prod.mk.injEq] at q
      exact Prod.ext q.1 (by omega)
    rw [← card_image_of_injOn inj]
    apply axisCap tree
    intro z r
    obtain ⟨a,e,rfl⟩ := mem_image.mp r
    exact (mem_filter.mp e).2
  have alt (i j : ℕ) (x : i < n) (y : j < n) (l : i ≤ j) :
      (i,j) ∈ H ∨ (i,j) ∈ G := by
    by_cases e : ∃ p ∈ C, i ≤ p ∧ p ≤ j
    · obtain ⟨p,u,o,b⟩ := e
      exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr x,mem_range.mpr y⟩,
        p,u,o,by simp only;omega⟩)
    push_neg at e
    have a : i ∈ range n \ C := mem_sdiff.mpr ⟨mem_range.mpr x,fun u => by have := e i u le_rfl;omega⟩
    have b : j ∈ range n \ C := mem_sdiff.mpr ⟨mem_range.mpr y,fun u => by have := e j u l;omega⟩
    have f : stamp C j = stamp C i := by
      unfold stamp
      congr 1
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨u,v⟩
        exact ⟨u,by have := e p u;omega⟩
      exact fun v => ⟨v.1,v.2.trans l⟩
    exact Or.inr (mem_biUnion.mpr ⟨stamp C i,mem_image_of_mem _ a,
      mem_product.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,f⟩⟩⟩)
  let T := H.image Prod.swap
  have cover : S ⊆ (H ∪ T) ∪ G := by
    rintro ⟨i,j⟩ z
    obtain ⟨u,v⟩ := mem_product.mp z
    have x := mem_range.mp u
    have y := mem_range.mp v
    rcases le_total i j with e|e
    · exact (alt i j x y e).elim (fun t => mem_union_left _ (mem_union_left _ t)) (mem_union_right _)
    rcases alt j i y x e with w|w
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j,i),w,rfl⟩))
    obtain ⟨k,q,w'⟩ := mem_biUnion.mp w
    obtain ⟨a,b⟩ := mem_product.mp w'
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,q,mem_product.mpr ⟨b,a⟩⟩)
  have overlap : 0 < (H ∩ T).card := by
    obtain ⟨i,p⟩ := ne
    have z := sub p
    have h : (i,i) ∈ H := mem_filter.mpr ⟨mem_product.mpr ⟨z,z⟩,
      i,p,le_rfl,by have := mem_range.mp z;simp only;omega⟩
    exact card_pos.mpr ⟨(i,i),mem_inter.mpr ⟨h,mem_image.mpr ⟨(i,i),h,rfl⟩⟩⟩
  have size := (card_le_card cover).trans (card_union_le _ _)
  have bound : G.card ≤ ∑ k ∈ keys n C, (gap n C k).card*(gap n C k).card := by
    unfold G
    apply le_trans card_biUnion_le
    simp only [card_product,le_refl]
  have v : T.card ≤ H.card := card_image_le
  have w := card_union_add_card_inter H T
  simp only [S,card_product,card_range] at size
  omega

#print axioms gapMass
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
