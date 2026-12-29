import Shared

namespace Audit.WindowPrice
open Finset
variable {ι α : Type} [DecidableEq ι] [DecidableEq α]

omit [DecidableEq ι] in
/-- Count one unit of capacity per usable item, even when an item
    occurs in several eligibility lists. -/
theorem supply {F K : ι → Finset α} {B : Finset ι}
    (sub : ∀ i ∈ B, F i ⊆ K i)
    (dis : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)) :
    (∑ i ∈ B, (F i).card) ≤ (B.biUnion K).card := by
  have h : (↑B : Set ι).PairwiseDisjoint F := by
    intro i hi j hj ne
    exact dis i hi j hj ne
  rw [← card_biUnion h]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, e⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i, hi, sub i hi e⟩

/-- J may be a strict subset of R. Only the prices on J are needed.
    A second copy of each item in R is counted, and a second copy
    outside R is counted only if a colour in D can use it. -/
theorem mixedPrice {F K : ι → Finset α} {B D : Finset ι} {J R : Finset α}
    {m w : ι → ℕ} (db : D ⊆ B) (jr : J ⊆ R)
    (sub : ∀ i ∈ B, F i ⊆ K i)
    (dis : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j))
    (low : ∀ i ∈ D, m i ≤ (F i).card)
    (extra : ∀ i ∈ B \ D, w i ≤ (F i).card + (F i ∩ J).card) :
    (∑ i ∈ B \ D, w i) + (∑ i ∈ D, 2 * m i) ≤
      (B.biUnion K).card + ((B.biUnion K) ∩ R).card +
        ((D.biUnion K) \ R).card := by
  have a := supply sub dis
  have b : (∑ i ∈ B, (F i ∩ R).card) ≤ (B.biUnion K ∩ R).card := by
    apply le_trans (supply (F := fun i => F i ∩ R) (K := fun i => K i ∩ R)
      (fun i hi => inter_subset_inter (sub i hi) (Subset.refl _))
      (fun i hi j hj n => (dis i hi j hj n).mono inter_subset_left inter_subset_left))
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp e).1⟩,(mem_inter.mp e).2⟩
  have c : (∑ i ∈ D, (F i \ R).card) ≤ (D.biUnion K \ R).card := by
    apply le_trans (supply (F := fun i => F i \ R) (K := fun i => K i \ R)
      (fun i hi => sdiff_subset_sdiff (sub i (db hi)) (Subset.refl _))
      (fun i hi j hj n => (dis i (db hi) j (db hj) n).mono sdiff_subset sdiff_subset))
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp e).1⟩,(mem_sdiff.mp e).2⟩
  have x : (∑ i ∈ B \ D, w i) ≤
      ∑ i ∈ B \ D, ((F i).card + (F i ∩ R).card) := by
    apply sum_le_sum
    exact fun i hi => (extra i hi).trans (Nat.add_le_add_left
      (card_le_card (inter_subset_inter (Subset.refl _) jr)) _)
  have y : (∑ i ∈ D, 2 * m i) ≤
      ∑ i ∈ D, ((F i).card + (F i ∩ R).card + (F i \ R).card) := by
    apply sum_le_sum
    intro i hi
    have := low i hi
    have := card_sdiff_add_card_inter (F i) R
    omega
  refine le_trans (Nat.add_le_add x y) ?_
  rw [sum_add_distrib (s := D), ← Nat.add_assoc, sum_sdiff db, sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add a b) c

omit [DecidableEq α] in
/-- In a triangle a vertex adjacent to all other vertices in its own
    support cannot belong to either of the two other supports. -/
theorem universalPrivate {X Y Z : Finset α} {E : α → α → Prop} {x : α}
    (xx : x ∈ X) (star : ∀ y ∈ X, x ≠ y → E x y)
    (triple : ∀ a ∈ X, a ∈ Y → a ∉ Z)
    (cross : ∀ a b, E a b → a ∈ Y → b ∉ Z)
    (meets : ∃ b ∈ X, b ∈ Z) : x ∉ Y := by
  intro h
  obtain ⟨b,hb,hz⟩ := meets
  have ne : x ≠ b := by
    intro eq
    subst b
    exact triple x xx h hz
  exact cross x b (star b hb ne) h hz

theorem windowMinimum (a b c r : ℕ)
    (x : 9 ≤ a) (y : 9 ≤ b) (z : 9 ≤ c)
    (slots : a+b+c ≤ 2*r) :
    14 ≤ r ∧ (r = 14 → a+b+c = 27 ∨ a+b+c = 28) := by omega

#print axioms supply
#print axioms mixedPrice
#print axioms universalPrivate
#print axioms windowMinimum

omit [DecidableEq ι] in
/-- Equality of the global capacity forces every individually
    allowable slot to be used somewhere. -/
theorem saturated {F K : ι → Finset α} {B : Finset ι}
    (sub : ∀ i ∈ B, F i ⊆ K i)
    (dis : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j))
    (full : (B.biUnion K).card ≤ ∑ i ∈ B, (F i).card) :
    B.biUnion F = B.biUnion K := by
  have h : (↑B : Set ι).PairwiseDisjoint F := by
    intro i hi j hj ne
    exact dis i hi j hj ne
  rw [← card_biUnion h] at full
  refine eq_of_subset_of_card_le ?_ full
  intro x hx
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,sub i hi e⟩

/-- Orient the colours so that the last one pays at least 51 and
    the second one has at least eleven sites. -/
theorem tight21 (x y z a b c : ℤ) (hx : x ≥ 10) (hy : y ≥ 11) (hz : z ≥ 11)
    (ha : 24 ≤ a) (ha' : x = 10 → 25 ≤ a) (hb : 24 ≤ b) (hc : 51 ≤ c)
    (room : a+b+c ≤ 100 - (x-10) - (x-10)*(y-11) -
      (x-10)*(z-11) - (y-11)*(z-11)) :
    c=51 ∧ b=24 ∧ ((x=10 ∧ a=25) ∨ (x=11 ∧ a=24)) ∧
    a+b+c = 100 - (x-10) - (x-10)*(y-11) -
      (x-10)*(z-11) - (y-11)*(z-11) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have h2 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)
  have h3 := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
  omega

/-- The exceptional tail profile is incompatible with saturation.
    h is the number of edges wholly in the first 24 right sites.
    The two weighted prices are inputs from the geometry calculation. -/
theorem tailContradiction (z t h : ℤ) (hz : 12 ≤ z) (ht : 5 ≤ t)
    (lim : t ≤ 8) (nh : 0 ≤ h)
    (occupied : t*(2*z-t-1) + 2*h ≤ 102)
    (five : t=5 → z ≤ 13 → 61 ≤ 51+h)
    (six : t=6 → z=12 → 54 ≤ 51+h) : False := by
  have g : t*(2*z-t-1) ≥ t*(23-t) := by
    apply mul_le_mul_of_nonneg_left <;> omega
  have k : t=5 ∨ t=6 ∨ t=7 ∨ t=8 := by omega
  rcases k with k|k|k|k <;> subst t <;> norm_num at * <;> omega

/-- A twenty-site triangle has to use one of the two designated edges. -/
theorem earlyEdge (a b c : ℕ) (P Q R : Prop) (cap : a+b+c ≤ 89)
    (p : a < 30 → P) (q : b < 30 → Q) (r : c < 30 → R) : P ∨ Q ∨ R := by
  by_cases x : a < 30
  · exact .inl (p x)
  by_cases y : b < 30
  · exact .inr (.inl (q y))
  exact .inr (.inr (r (by omega)))

#print axioms saturated
#print axioms tight21
#print axioms tailContradiction
#print axioms earlyEdge
/-- For arbitrary eligibility lists, and J = R, the mixed upper bound is
    attained. This is a statement about allocating slots before imposing
    any geometric feasibility conditions. -/
theorem sharpSupply {B D : Finset ι} (K : ι → Finset α) (R : Finset α)
    (db : D ⊆ B) :
    ∃ F : ι → Finset α, (∀ i ∈ B, F i ⊆ K i) ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (F i) (F j)) ∧
      (∑ i ∈ B \ D, ((F i).card + (F i ∩ R).card)) +
      (∑ i ∈ D, 2 * (F i).card) =
      (B.biUnion K).card + ((B.biUnion K) ∩ R).card +
        ((D.biUnion K) \ R).card := by
  classical
  let owners : α → Finset ι := fun x =>
    (if x ∈ D.biUnion K then D else B).filter (fun i => x ∈ K i)
  have ex (x) (h : x ∈ B.biUnion K) : (owners x).Nonempty := by
    by_cases t : x ∈ D.biUnion K
    · obtain ⟨i,hi,e⟩ := mem_biUnion.mp t
      exact ⟨i,by simp only [owners,if_pos t,mem_filter]; exact ⟨hi,e⟩⟩
    · obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
      exact ⟨i,by simp only [owners,if_neg t,mem_filter]; exact ⟨hi,e⟩⟩
  let pick (x : α) (h : x ∈ B.biUnion K) := Classical.choose (ex x h)
  let F := fun i => (B.biUnion K).attach.filter (fun x => pick x.val x.property = i)
  let A := fun i => (F i).image Subtype.val
  have eq (x : α) (i : ι) : x ∈ A i ↔ ∃ h, pick x h = i := by
    constructor
    · intro hx
      obtain ⟨s,m,rfl⟩ := mem_image.mp hx
      exact ⟨s.property,(mem_filter.mp m).2⟩
    · rintro ⟨h,t⟩
      exact mem_image.mpr ⟨⟨x,h⟩,mem_filter.mpr ⟨mem_attach _ _,t⟩,rfl⟩
  have spec (x : α) (h : x ∈ B.biUnion K) :
      pick x h ∈ (if x ∈ D.biUnion K then D else B) ∧ x ∈ K (pick x h) :=
    mem_filter.mp (Classical.choose_spec (ex x h))
  have sub : ∀ i, A i ⊆ K i := by
    intro i x hx
    obtain ⟨h,rfl⟩ := (eq x i).mp hx
    exact (spec x h).2
  have dis : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,rfl⟩ := (eq x i).mp hx
    exact ne ((eq x j).mp hy).choose_spec
  have cover : B.biUnion A = B.biUnion K := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨i,hi,sub i t⟩
    · intro h
      refine mem_biUnion.mpr ⟨pick x h,?_,(eq x _).mpr ⟨h,rfl⟩⟩
      have t := (spec x h).1
      split at t
      · exact db t
      · exact t
  have coverD : D.biUnion A = D.biUnion K := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨i,hi,sub i t⟩
    · intro h
      have hz := biUnion_subset_biUnion_of_subset_left K db h
      refine mem_biUnion.mpr ⟨pick x hz,?_,(eq x _).mpr ⟨hz,rfl⟩⟩
      simpa only [if_pos h] using (spec x hz).1
  refine ⟨A,fun i _ => sub i,fun i _ j _ => dis i j,?_⟩
  rw [← cover,← coverD]
  have all : (↑B : Set ι).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact dis i j ne
  have inner : (↑B : Set ι).PairwiseDisjoint (fun i => A i ∩ R) := by
    intro i _ j _ ne
    exact (dis i j ne).mono inter_subset_left inter_subset_left
  have outer : (↑D : Set ι).PairwiseDisjoint (fun i => A i \ R) := by
    intro i _ j _ ne
    exact (dis i j ne).mono sdiff_subset sdiff_subset
  have f : B.biUnion A ∩ R = B.biUnion (fun i => A i ∩ R) := by
    ext x
    simp only [mem_biUnion, mem_inter]
    grind
  have g : D.biUnion A \ R = D.biUnion (fun i => A i \ R) := by
    ext x
    simp only [mem_biUnion, mem_sdiff]
    grind
  have dbl : (∑ i ∈ D, 2 * (A i).card) =
      ∑ i ∈ D, ((A i).card + (A i ∩ R).card + (A i \ R).card) := by
    apply sum_congr rfl
    intro i _
    have := card_sdiff_add_card_inter (A i) R
    omega
  rw [f,g,card_biUnion all,card_biUnion inner,card_biUnion outer,dbl,
    sum_add_distrib (s := D),← Nat.add_assoc,sum_sdiff db,sum_add_distrib]

#print axioms sharpSupply
/-- The two colours of smaller edge price exhaust the capacity
    in the exceptional 21-site case. -/
theorem middleSize (x y z a b c : ℤ) (hx : x ≥ 10) (hy : y ≥ 11) (hz : z ≥ 12)
    (ha : 24 ≤ a) (ha' : x = 10 → 25 ≤ a) (hb : 24 ≤ b) (hc : 51 ≤ c)
    (room : a+b+c ≤ 100 - (x-10) - (x-10)*(y-11) -
      (x-10)*(z-11) - (y-11)*(z-11)) : y = 11 ∧ x = 10 := by
  obtain ⟨_, _, h, h'⟩ := tight21 x y z a b c hx hy (by omega) ha ha' hb hc room
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have h2 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (show 11 ≤ z by omega))
  have h3 : (y-11)*(z-11) ≥ y-11 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]
  have h4 : (x-10)*(z-11) ≥ x-10 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)]
  omega

/-- For a 22-site union the capacity is symmetric in the excess
    support sizes i,j,k above ten. The support with few core sites
    has excess k between two and six. -/
theorem largeRoom (i j k : ℤ) (hi : i ≥ 0) (hj : j ≥ 1)
    (hk : k ≥ 2) (hk' : k ≤ 6) :
    107 + 2*(i+j+k) - i*j - j*k - k*i ≤ if i = 0 then 115 else 110 := by
  split
  · rename_i h
    subst i
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)]
  · have li : i ≥ 1 := by omega
    have lk : k ≥ 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr li) (sub_nonneg.mpr hj),
      mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr lk),
      mul_nonneg (sub_nonneg.mpr lk) (sub_nonneg.mpr li)]

/-- A short core cannot coexist with another short core or with
    both partners avoiding both designated pairs. -/
theorem shortPartner (i j k a b c : ℤ) (hi : i ≥ 0) (hj : j ≥ 1)
    (hk : k ≥ 2) (hk' : k ≤ 6) (ha : 24 ≤ a) (hb : 24 ≤ b) (hc : 51 ≤ c)
    (P Q : Prop) (first : ¬P → 30 ≤ a) (second : ¬Q → 30 ≤ b)
    (ten : i = 0 → ¬P → 36 ≤ a)
    (room : a + b + c ≤ 107 + 2*(i+j+k) - i*j - j*k - k*i) :
    a < 51 ∧ b < 51 ∧ (P ∨ Q) := by
  have h := largeRoom i j k hi hj hk hk'
  by_cases p : P <;> by_cases q : Q <;> simp [p,q] at * <;> split at h <;> omega

/-- Consequence of the total size bound after the finite exclusions. -/
theorem largeBank {X I R : Finset α} (isolated : 10 ≤ I.card)
    (dis : Disjoint X I) (eq : X ∪ I ⊆ R) (sites : 20 ≤ X.card)
    (excluded : X.card ≠ 20) (limit : R.card ≤ 32) :
    31 ≤ R.card ∧ (X.card = 21 ∨ X.card = 22) ∧ (X.card = 22 → I.card = 10) := by
  have t := card_le_card eq
  rw [card_union_of_disjoint dis] at t
  omega

#print axioms middleSize
#print axioms largeRoom
#print axioms shortPartner
#print axioms largeBank
end Audit.WindowPrice
