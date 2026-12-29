import Join
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
abbrev Mask := Finset ℕ
abbrev Ix (n : ℕ) := Fin (n+2)
abbrev Pair (n : ℕ) := Ix n × Ix n
abbrev Rect (n : ℕ) := Pair n × Pair n
abbrev Sig (n : ℕ) := Ix n × Pair n
abbrev Cell (n : ℕ) := Rect n × Pair n × Sig n
abbrev Cut (n : ℕ) := Bool × Ix n
abbrev Field := ℕ → ℕ → Bool
variable {n : ℕ}
def clip (n x : ℕ) : Ix n := ⟨min x (n+1), by omega⟩
@[simp] theorem clipped {x : ℕ} (h : x ≤ n+1) : (clip n x).val = x :=
  min_eq_left h
def inside (R : Rect n) (x y : ℕ) : Prop :=
  R.1.1.val ≤ x ∧ x < R.1.2.val ∧ R.2.1.val ≤ y ∧ y < R.2.2.val
instance (R : Rect n) (x y : ℕ) : Decidable (inside R x y) := by unfold inside; infer_instance
def fits (R : Rect n) (P : Mask) : Prop :=
  ∀ i ∈ P, i < n ∧ inside R i (n-1-i)
theorem inBank {R : Rect n} {P : Mask} (h : fits R P) : P ⊆ range n :=
  fun _ u => mem_range.mpr (h _ u).1
def region (F : Field) (R : Rect n) (E : Pair n) (P : Mask) : Region :=
  fun x y => inside R x y ∧ (F x y = true ∨ x < E.1.val ∨ y < E.2.val ∨ hits n P x y)
def sig (n : ℕ) (P : Mask) : Sig n :=
  (clip n P.card, clip n (P.sup fun i => i+1), clip n (P.sup fun i => n-i))
theorem sigCard {P : Mask} (h : P ⊆ range n) : (sig n P).1.val = P.card := by
  have := card_le_card h
  rw [card_range] at this
  exact clipped (by omega)
theorem sigX {P : Mask} (h : P ⊆ range n) (x : ℕ) :
    x < (sig n P).2.1.val ↔ ∃ i ∈ P, x ≤ i := by
  have b : (P.sup fun i => i+1) ≤ n+1 := Finset.sup_le_iff.mpr fun i hi => by
    have := mem_range.mp (h hi); omega
  change x < (clip n _).val ↔ _
  rw [clipped b, Finset.lt_sup_iff]; simp only [Nat.lt_succ_iff]
theorem sigY (P : Mask) (y : ℕ) :
    y < (sig n P).2.2.val ↔ ∃ i ∈ P, i+y < n := by
  have b : (P.sup fun i => n-i) ≤ n+1 := Finset.sup_le_iff.mpr fun i _ => by omega
  change y < (clip n _).val ↔ _
  rw [clipped b, Finset.lt_sup_iff]
  exact exists_congr fun i => and_congr_right fun _ => by omega
def valAt (b : Bool) (x y : ℕ) := if b then x else y
def low (R : Rect n) (c : Cut n) : Rect n :=
  if c.1 then ((R.1.1,min R.1.2 c.2),R.2) else (R.1,(R.2.1,min R.2.2 c.2))
def high (R : Rect n) (c : Cut n) : Rect n :=
  if c.1 then ((max R.1.1 c.2,R.1.2),R.2) else (R.1,(max R.2.1 c.2,R.2.2))
theorem valMax (a b : Ix n) : (max a b).val = max a.val b.val := by simp [max_def]; split <;> rfl
def extend (E : Pair n) (c : Cut n) (t : Sig n) : Pair n :=
  if c.1 then (E.1,max E.2 t.2.2) else (max E.1 t.2.1,E.2)
theorem inLow (R : Rect n) (c : Cut n) (x y : ℕ) :
    inside (low R c) x y ↔ inside R x y ∧ valAt c.1 x y < c.2.val := by
  rcases c with ⟨_|_,k⟩ <;> simp [inside,low,valAt] <;> omega
theorem inHigh (R : Rect n) (c : Cut n) (x y : ℕ) :
    inside (high R c) x y ↔ inside R x y ∧ c.2.val ≤ valAt c.1 x y := by
  rcases c with ⟨_|_,k⟩ <;> simp [inside,high,valAt] <;> omega
variable {R : Rect n} {c : Cut n} {P Q : Mask}
theorem splitMask (c : Cut n) (h : fits R P) :
    ∃ U V, fits (low R c) U ∧ fits (high R c) V ∧ P = U ∪ V := by
  let f := fun i => valAt c.1 i (n-1-i) < c.2.val
  refine ⟨P.filter f, P.filter (fun i => ¬ f i),?_,?_,(filter_union_filter_neg_eq f P).symm⟩
  · intro i e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact ⟨(h i a).1, (inLow ..).mpr ⟨(h i a).2,b⟩⟩
  intro i e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact ⟨(h i a).1, (inHigh ..).mpr ⟨(h i a).2,le_of_not_gt b⟩⟩
theorem mergeFits (p : fits (low R c) P) (q : fits (high R c) Q) :
    fits R (P ∪ Q) ∧ Disjoint P Q := by
  constructor
  · intro i e
    rcases mem_union.mp e with a|a
    · exact ⟨(p i a).1, ((inLow ..).mp (p i a).2).1⟩
    exact ⟨(q i a).1, ((inHigh ..).mp (q i a).2).1⟩
  exact disjoint_left.mpr fun i a b =>
    not_lt_of_ge ((inHigh ..).mp (q i b).2).2 ((inLow ..).mp (p i a).2).2
def price (w : ℕ → ℕ) (P : Mask) := ∑ i ∈ P, w i
theorem sigJoin {U V : Mask} (p : fits (low R c) P) (q : fits (high R c) Q)
    (u : fits (low R c) U) (v : fits (high R c) V)
    (a : sig n P = sig n U) (b : sig n Q = sig n V) :
    sig n (P ∪ Q) = sig n (U ∪ V) := by
  have m : P.card = U.card := by rw [←sigCard (inBank p),a,sigCard (inBank u)]
  have k : Q.card = V.card := by rw [←sigCard (inBank q),b,sigCard (inBank v)]
  have eq (A B : Mask) (d : Disjoint A B) :
      sig n (A ∪ B) = (clip n (A.card+B.card), max (sig n A).2.1 (sig n B).2.1,
        max (sig n A).2.2 (sig n B).2.2) := by
    simp only [sig,card_union_of_disjoint d,sup_union,Prod.mk.injEq,true_and]
    constructor <;> apply Fin.ext <;> simp [clip] <;> omega
  rw [eq P Q (mergeFits p q).2,eq U V (mergeFits u v).2,a,b,m,k]
def below (A : Region) (c : Cut n) : Region := fun x y => A x y ∧ valAt c.1 x y < c.2.val
def above (A : Region) (c : Cut n) : Region := fun x y => A x y ∧ c.2.val ≤ valAt c.1 x y
theorem lowImage (F : Field) (E : Pair n) (P : Mask) (q : fits (high R c) Q) :
    below (region F R E (P ∪ Q)) c = region F (low R c) (extend E c (sig n Q)) P := by
  funext x y; apply propext
  have e : hits n (P ∪ Q) x y ↔ hits n P x y ∨ hits n Q x y := by
    simp only [hits,mem_union]; grind
  simp only [below,region,inLow,e]
  by_cases g : valAt c.1 x y < c.2.val
  · rcases c with ⟨b,k⟩
    cases b
    · have eq : hits n Q x y ↔ x < (sig n Q).2.1.val := by
        rw [sigX (inBank q)]
        refine ⟨fun ⟨i,h,m,_⟩ => ⟨i,h,m⟩,?_⟩
        rintro ⟨i,h,m⟩
        have z := ((inHigh ..).mp (q i h).2).2
        simp [valAt] at g z
        exact ⟨i,h,m,by omega⟩
      simp only [eq,extend,Bool.false_eq_true,↓reduceIte,valMax,lt_max_iff]; tauto
    have eq : hits n Q x y ↔ y < (sig n Q).2.2.val := by
      rw [sigY]
      refine ⟨fun ⟨i,h,_,m⟩ => ⟨i,h,m⟩,?_⟩
      rintro ⟨i,h,m⟩
      have z := ((inHigh ..).mp (q i h).2).2
      simp [valAt] at g z
      exact ⟨i,h,by omega,m⟩
    simp only [eq,extend,↓reduceIte,valMax,lt_max_iff]; tauto
  tauto
theorem highImage (F : Field) (E : Pair n) (Q : Mask) (p : fits (low R c) P) :
    above (region F R E (P ∪ Q)) c = region F (high R c) E Q := by
  funext x y; apply propext
  simp only [above,region,inHigh,hits,mem_union]
  have h (i) (m : i ∈ P) : c.2.val ≤ valAt c.1 x y → x ≤ i → i+y<n → False := by
    have z := ((inLow ..).mp (p i m).2).2
    unfold valAt at *
    split_ifs at * <;> omega
  grind
theorem oneContact (F : Field) (E : Pair n) (p : fits R P)
    (h : Unique (region F R E P)) : P.card ≤ 1 := by
  have z (i) (e : i ∈ P) : region F R E P i (n-1-i) := by
    have a := p i e
    exact ⟨a.2,Or.inr (Or.inr (Or.inr ⟨i,e,le_rfl,by omega⟩))⟩
  exact card_le_one.mpr fun i a j b => (h _ _ _ _ (z i a) (z j b)).1
#print axioms lowImage
#print axioms highImage
#print axioms oneContact
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
