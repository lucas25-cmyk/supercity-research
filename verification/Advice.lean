import Wiring
import Mathlib.Data.Finset.Sort
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
namespace Advice
set_option maxHeartbeats 4000000

def Clip (n u : ℕ) : Region := fun x y => x+y<n ∧ x≤u ∧ y≤u
def Hard (n u c : ℕ) : Prop := ∀ ⦃A d a b⦄, Axis d A →
  (∀ x y, Clip n u x y → A (a+x) (b+y)) → c≤d

theorem expand {m v c : ℕ} (old : Hard m v c) (i j n u : ℕ)
    (h : c ≤ i+j+2) (w : 2^i+2^j≤n) (z : 2^i+m≤n)
    (p : 2^i+v≤u) (q : 2^j≤u) : Hard n u (c+1) := by
  intro A d a b t f
  have pos : 0<2^i := by positivity
  have pos' : 0<2^j := by positivity
  cases t with
  | leaf uniq =>
    have := uniq _ _ _ _ (f 0 0 (by unfold Clip;omega)) (f 1 0 (by unfold Clip;omega))
    omega
  | row k L R =>
    by_cases cut : a+2^i<k
    · have e := lower L (i+1) (j+1) a b (by
        intro x y e
        simp only [corner,side] at e
        exact ⟨f _ _ (by unfold Clip; omega),by omega⟩)
      omega
    have e := old (a:=a+2^i) (b:=b) R (by
      intro x y e
      rw [Nat.add_assoc]
      unfold Clip at e
      exact ⟨f _ _ (by unfold Clip;omega),by omega⟩)
    omega
  | col k L R =>
    by_cases cut : b+2^i<k
    · have e := lower L (j+1) (i+1) a b (by
        intro x y e
        simp only [corner,side] at e
        exact ⟨f _ _ (by unfold Clip;omega),by omega⟩)
      omega
    have e := old (a:=a) (b:=b+2^i) R (by
      intro x y e
      rw [Nat.add_assoc]
      unfold Clip at e
      exact ⟨f _ _ (by unfold Clip;omega),by omega⟩)
    omega

theorem clip80 (t : ℕ) : Hard (80*2^t) (64*2^t) (2*t+13) := by
  have s : Hard (32*2^t) (16*2^t) (2*t+10) := by
    intro A d a b g f
    have w := lower g (t+4+1) (t+4+1) a b (by
      intro x y u
      simp only [corner,side,pow_add] at u
      norm_num at u
      exact f _ _ (by unfold Clip;omega))
    omega
  have v := expand s (t+3) (t+5) (40*2^t) (32*2^t) (by omega)
    (by simp only [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
    (by rw [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
  have w := expand v (t+4) (t+5) (56*2^t) (48*2^t) (by omega)
    (by simp only [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
    (by rw [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
  exact expand w (t+4) (t+6) (80*2^t) (64*2^t) (by omega)
    (by simp only [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
    (by rw [pow_add];ring_nf;omega) (by rw [pow_add];ring_nf;omega)
#print axioms clip80

-- A failed right-hand contact is indexed by the number of sites to its right.
def install (r : ℕ) := (range (112*r)).filter (fun i => i<9*r ∨ 80*r≤i)
def live (r : ℕ) (D : Finset ℕ) :=
  (install r).filter fun i => 112*r-1-i ∉ D
def jointMiss (r : ℕ) (L : Finset (Finset ℕ)) : Region :=
  fun x y => ∃ D ∈ L, misses (112*r) (live r D) x y

theorem strictCuts (f : ℕ → ℕ) (s : StrictMono f) : Cuts f := by
  intro k
  have ex : ∃ j, k ≤ f j := ⟨k,s.id_le k⟩
  refine ⟨Nat.find ex,fun x => ⟨?_,fun u => Nat.lt_of_not_ge (Nat.find_min ex u)⟩⟩
  exact fun a => lt_of_not_ge fun b => a.not_ge ((Nat.find_spec ex).trans (s.monotone b))

theorem unionBound (t : ℕ) (L : Finset (Finset ℕ))
    (inside : L.biUnion id ⊆ range (32*2^t))
    (dec : Axis (2*t+12) (jointMiss (2^t) L)) :
    (L.biUnion id).card < 9*2^t := by
  let r := 2^t
  have pos : 0<r := by unfold r;positivity
  by_contra! big
  obtain ⟨U,sub,cnt⟩ := exists_subset_card_eq big
  let f := U.orderEmbOfFin cnt
  have top (i : Fin (9*r)) : f i < 32*r :=
    mem_range.mp (inside (sub (orderEmbOfFin_mem U cnt i)))
  let g := fun i => if h : i<9*r then f ⟨i,h⟩ else i+23*r
  have ord : StrictMono g := by
    intro i j ij
    change i<j at ij
    unfold g
    split_ifs with u v w
    · exact f.strictMono (show (⟨i,u⟩ : Fin (9*r)) < ⟨j,v⟩ from ij)
    · have := top ⟨i,u⟩
      omega
    · omega
    · omega
  have nonempty : ∃ D ∈ L, True := by
    obtain ⟨D,e,_⟩ := mem_biUnion.mp (sub (orderEmbOfFin_mem U cnt ⟨0,by change 0<9*r;omega⟩))
    exact ⟨D,e,trivial⟩
  have small : Axis (2*t+12) (Clip (80*r) (64*r)) := by
    have xo : StrictMono (fun x : ℕ => 9*r+x) := by intro a b h;exact Nat.add_lt_add_left h _
    apply move dec _ _ (strictCuts _ xo) (strictCuts _ ord)
    · intro x y z
      unfold Clip at z
      change ∃ D ∈ L, misses (112*r) (live r D) (9*r+x) (g y)
      unfold g
      split_ifs with ysmall
      · have v := top ⟨y,ysmall⟩
        obtain ⟨D,d,m⟩ := mem_biUnion.mp (sub (orderEmbOfFin_mem U cnt ⟨y,ysmall⟩))
        change f ⟨y,ysmall⟩ ∈ D at m
        refine ⟨D,d,Or.inr ⟨by omega,?_,?_⟩⟩
        · simp only [live,install,mem_filter];omega
        · intro u
          have bad := (mem_filter.mp u).2
          rw [show 112*r-1-(112*r-1-f ⟨y,ysmall⟩) = f ⟨y,ysmall⟩ by omega] at bad
          exact bad m
      · obtain ⟨D,d,_⟩ := nonempty
        refine ⟨D,d,Or.inr ⟨by omega,?_,?_⟩⟩ <;> simp only [live,install,mem_filter] <;> omega
    · exact fun _ _ _ _ _ _ a b => ⟨xo.injective a,ord.injective b⟩
  have w := clip80 t (a:=0) (b:=0) small (by intro x y h;simpa using h)
  omega

theorem countWords (t : ℕ) (codes : Finset (Finset (Finset ℕ)))
    (cover : (range (32*2^t)).powersetCard (6*2^t) ⊆ codes.biUnion id)
    (valid : ∀ L ∈ codes, L ⊆ (range (32*2^t)).powersetCard (6*2^t) ∧
      Axis (2*t+12) (jointMiss (2^t) L)) :
    (32*2^t).choose (6*2^t) ≤ codes.card * (9*2^t-1).choose (6*2^t) := by
  have u := (card_le_card cover).trans
    (card_biUnion_le_card_mul codes id ((9*2^t-1).choose (6*2^t)) (by
      intro L e
      obtain ⟨sub,d⟩ := valid L e
      have f := unionBound t L (by
        intro i z
        obtain ⟨D,g,h⟩ := mem_biUnion.mp z
        exact (mem_powersetCard.mp (sub g)).1 h) d
      have k : L ⊆ (L.biUnion id).powersetCard (6*2^t) := by
        intro D g
        exact mem_powersetCard.mpr ⟨fun i z => mem_biUnion.mpr ⟨D,g,z⟩,
          (mem_powersetCard.mp (sub g)).2⟩
      have s := card_le_card k
      rw [card_powersetCard] at s
      exact s.trans (Nat.choose_le_choose _ (by omega))))
  simpa only [card_powersetCard,card_range] using u
#print axioms unionBound
#print axioms countWords

theorem ratio (m n a b s k : ℕ)
    (cond : ∀ i, s≤i → i<s+k → a*(m-i) ≤ b*(n-i)) :
    a^k * m.descFactorial (s+k) * n.descFactorial s ≤
    b^k * n.descFactorial (s+k) * m.descFactorial s := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have e := Nat.mul_le_mul (cond (s+k) (by omega) (by omega))
      (ih (fun i h q => cond i h (by omega)))
    rw [←Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    simpa only [mul_comm, mul_assoc, mul_left_comm] using e

theorem exponential (r : ℕ) :
    2^(12*r) * (9*r).choose (6*r) ≤ (32*r).choose (6*r) := by
  have u := ratio (9*r) (32*r) 7 2 0 (3*r) (by intro i h q;omega)
  simp only [zero_add,Nat.descFactorial_zero,mul_one] at u
  have v := ratio (9*r) (32*r) 14 3 (3*r) (3*r) (by intro i h q;omega)
  rw [show 3*r+3*r=6*r by omega] at v
  have w := Nat.mul_le_mul_left (7^(3*r)) v
  have q := Nat.mul_le_mul_left (3^(3*r)*(32*r).descFactorial (6*r)) u
  have z : (32*r).descFactorial (3*r) *
      (98^(3*r)*(9*r).descFactorial (6*r)) ≤
      (32*r).descFactorial (3*r) * (6^(3*r)*(32*r).descFactorial (6*r)) := by
    calc
      _ = 7^(3*r) * (14^(3*r)*(9*r).descFactorial (6*r)*(32*r).descFactorial (3*r)) := by
        rw [show (98:ℕ) = 7*14 by decide, mul_pow];ring
      _ ≤ _ := w
      _ = 3^(3*r)*(32*r).descFactorial (6*r)*(7^(3*r)*(9*r).descFactorial (3*r)) := by ring
      _ ≤ _ := q
      _ = _ := by rw [show (6:ℕ)=3*2 by decide, mul_pow];ring
  have j := Nat.le_of_mul_le_mul_left z (Nat.descFactorial_pos.mpr (by omega))
  have a : 6^(3*r)*(2^(12*r)*(9*r).descFactorial (6*r)) ≤
      6^(3*r)*(32*r).descFactorial (6*r) := by
    apply le_trans _ j
    rw [← mul_assoc,show 12*r = 4*(3*r) by omega,pow_mul 2 4,←mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have f := Nat.le_of_mul_le_mul_left a (by positivity)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.factorial_pos _)

theorem linearBits (t B : ℕ) (codes : Finset (Finset (Finset ℕ)))
    (cover : (range (32*2^t)).powersetCard (6*2^t) ⊆ codes.biUnion id)
    (valid : ∀ L ∈ codes, L ⊆ (range (32*2^t)).powersetCard (6*2^t) ∧
      Axis (2*t+12) (jointMiss (2^t) L))
    (budget : codes.card ≤ 2^B) : 12*2^t ≤ B := by
  have z := exponential (2^t)
  have u := (z.trans (countWords t codes cover valid)).trans
    (Nat.mul_le_mul budget (Nat.choose_le_choose _ (show 9*2^t-1≤9*2^t by omega)))
  have s := Nat.le_of_mul_le_mul_right u (Nat.choose_pos (by omega))
  by_contra! no
  have y := Nat.pow_lt_pow_right (show (1:ℕ)<2 by decide) no
  omega
#print axioms linearBits
end Advice
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
