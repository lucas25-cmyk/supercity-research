import Advice
import Mathlib.Tactic.Linarith
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 4500000

-- If the hit image fits 4096 r^2 leaves then the gaps have square mass
-- above 4352 r^2.  If the miss image fits, m<80r. Combine both facts.
theorem massGap {r m : ℕ} (g : ℕ → ℕ) (I : Finset ℕ)
    (bounded : m < 80*r) (total : ∑ i ∈ I, g i = m)
    (large : 4352*r*r < ∑ i ∈ I, g i*g i) :
    65*r < m ∧ ∃ i ∈ I, 64*r < g i := by
  have rpos : 0 < r := by omega
  have someLarge : ∃ i ∈ I, m < 2*g i := by
    by_contra! no
    have w : 2*(∑ i ∈ I, g i*g i) ≤ m*m := by
      rw [mul_sum,← total]
      apply le_trans _ (le_of_eq (mul_sum I g (∑ i ∈ I, g i)).symm)
      apply sum_le_sum
      intro i u
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by rw [total];exact no i u)
    nlinarith [Nat.mul_le_mul bounded.le bounded.le]
  obtain ⟨i,u,d⟩ := someLarge
  let z := ∑ j ∈ I.erase i, g j
  have q : g i + z = m := (add_sum_erase I g u).trans total
  have e : (∑ j ∈ I.erase i, g j*g j) ≤ z*z := by
    change _ ≤ z * (∑ j ∈ I.erase i, g j)
    rw [mul_sum]
    apply sum_le_sum
    intro j t
    exact Nat.mul_le_mul_right _ (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) t)
  rw [← add_sum_erase I (fun j => g j*g j) u] at large
  have w : 4352*r*r < g i*g i + z*z := lt_of_lt_of_le large (Nat.add_le_add_left e _)
  have size : 4352*r*r < m*m := by rw [←q];nlinarith
  have gap : 64*r < g i := by
    by_contra! small
    have p : z≤80*r-g i := by omega
    have aux := Nat.mul_le_mul p p
    have id : 80*r-g i+g i=80*r := by omega
    by_cases low : g i ≤ 40*r
    · nlinarith [Nat.mul_le_mul low low, Nat.mul_le_mul (show z ≤ 40*r by omega) (show z ≤ 40*r by omega)]
    have a : 64*r-g i+g i=64*r := by omega
    have factor := Nat.mul_le_mul_left (64*r-g i) (show 16*r ≤ g i by omega)
    nlinarith [congrArg (fun w : ℕ => w*w) id, congrArg (fun w : ℕ => w*g i) id,
       congrArg (fun w : ℕ => w*g i) a, congrArg (fun w : ℕ => w*r) a]
  refine ⟨?_,i,u,gap⟩
  by_contra! no
  nlinarith [Nat.mul_le_mul no no]

#print axioms massGap

theorem classBound {r m l u : ℕ} (L : Finset (Finset ℕ))
    (arity : ∀ D ∈ L, D.card=6*r)
    (common : 65*r<m)
    (left : m+l<80*r) (right : m+u<80*r)
    (exposure : (L.biUnion id).card ≤ m+l+u) :
    L.card ≤ (95*r).choose (6*r) := by
  have k : L ⊆ (L.biUnion id).powersetCard (6*r) := by
    intro D h
    exact mem_powersetCard.mpr ⟨fun i z => mem_biUnion.mpr ⟨D,h,z⟩,arity D h⟩
  have s := card_le_card k
  rw [card_powersetCard] at s
  exact s.trans (Nat.choose_le_choose _ (by omega))

theorem allWords (r B : ℕ) (codes : Finset (Finset (Finset ℕ)))
    (cover : (range (112*r)).powersetCard (6*r) ⊆ codes.biUnion id)
    (bounded : ∀ L ∈ codes, L.card ≤ (95*r).choose (6*r))
    (budget : codes.card ≤ 2^B) : r≤B := by
  have w := (card_le_card cover).trans (card_biUnion_le_card_mul codes id _ bounded)
  rw [card_powersetCard,card_range] at w
  have ratio1 := ratio (95*r) (112*r) 112 95 0 (6*r) (by intro i h q;omega)
  simp only [zero_add,Nat.descFactorial_zero,mul_one] at ratio1
  have f : 95^(6*r)*(2^r*(95*r).descFactorial (6*r)) ≤
      95^(6*r)*(112*r).descFactorial (6*r) := by
    apply le_trans _ ratio1
    rw [←mul_assoc,pow_mul 95 6,←mul_pow,pow_mul 112 6]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have ex := Nat.le_of_mul_le_mul_left f (by positivity)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm] at ex
  have t := Nat.le_of_mul_le_mul_left ex (Nat.factorial_pos _)
  have z := Nat.le_of_mul_le_mul_right (t.trans w) (Nat.choose_pos (by omega))
  by_contra! no
  exact (Nat.pow_lt_pow_right (show (1:ℕ)<2 by decide) no).not_ge (z.trans budget)

-- No message. A gate with two possible losses has a miss witness for every output.
theorem blind (t d : ℕ) (P : Finset ℕ)
    (dec : Axis d (fun x y => ∃ D : Finset ℕ, D.card ≤ 2 ∧
      D ⊆ P ∧ misses (112*2^t) (P \ D) x y)) :
    2*t+14 ≤ d := by
  let n := 112*2^t
  have z := fourteen (t+3) (a:=0) (b:=0) dec (by
    intro x y h
    rw [show 14*2^(t+3) = n by unfold n;rw [pow_add];ring] at h
    let T : Finset ℕ := {x,n-1-y}
    have s : T.card ≤ 2 := by
      apply le_trans (card_insert_le ..)
      simp
    refine ⟨T ∩ P,(card_le_card inter_subset_left).trans s,inter_subset_right,Or.inr ?_⟩
    simp only [zero_add]
    refine ⟨h,?_,?_⟩
    · simp [T]
    · change n-1-y ∉ P \ (T ∩ P)
      simp [T])
  omega
#print axioms classBound
#print axioms allWords
#print axioms blind
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
