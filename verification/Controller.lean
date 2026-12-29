import Runtime
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

-- A permitted reader takes (true for a prefix, length) or (false for a suffix, length).
-- The alternative branch uses n ≤ i+k, with zero-based physical i.
abbrev Reader := Bool → ℕ → Bool
def Reads (n : ℕ) (S : ℕ → Prop) (get : Reader) :=
  ∀ b k, 0 < k → k ≤ n →
    (get b k = true ↔ ∃ i, S i ∧ (if b then i < k else n ≤ i+k))
def sampleBit (n : ℕ) (get : Reader) (b : Bool) (k : ℕ) : Bool :=
  if k = 0 then false else if n < k then true else get b k
def walk (get : Reader) : Tree n → Run (ℕ × ℕ)
  | .done z => ⟨(z.1.val,z.2.val),0⟩
  | .fork c l r =>
    let a := if sampleBit n get c.1 c.2.val then walk get l else walk get r
    ⟨a.out,a.work + (if 0 < c.2.val ∧ c.2.val ≤ n then 1 else 0)⟩
variable {get : Reader} {S : ℕ → Prop} {x y : ℕ}
theorem probe (s : spans n S x y) (h : Reads n S get) (b : Bool) (k : ℕ) :
    sampleBit n get b k = true ↔ valAt b x y < k := by
  unfold sampleBit
  split
  · simp_all
  split
  · rcases s with ⟨p,q,_⟩|⟨v,_⟩ <;> cases b <;> simp [valAt] <;> omega
  rw [h b k (by omega) (by omega)]
  rcases s with ⟨p,q,f⟩|⟨v,a,t,u⟩
  · cases b <;> simp [f,valAt] <;> omega
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,valAt]
    constructor
    · rintro ⟨i,c,j⟩
      have := u i c; omega
    exact fun _ => ⟨_,t,by omega⟩
  simp only [↓reduceIte,valAt]
  constructor
  · rintro ⟨i,c,j⟩
    have := u i c; omega
  exact fun m => ⟨_,a,m⟩
theorem walks (s : spans n S x y) (h : Reads n S get) (t : Tree n) :
    (walk get t).out = reply t x y ∧ (walk get t).work ≤ height t := by
  induction t with
  | done z => exact ⟨rfl,le_rfl⟩
  | fork c l r il ir =>
    simp only [walk,reply,height,probe s h]
    split
    · exact ⟨il.1,by split <;> omega⟩
    exact ⟨ir.1,by split <;> omega⟩
def controller (z : Design n) (first : Bool) (get : Reader) : Run (ℕ × ℕ) :=
  let a := walk get (if first then z.positive else z.negativeTree)
  ⟨a.out,a.work+1⟩
theorem endToEnd {z : Design n} (e : (optimize F n w d).out = some z)
    (s : spans n S x y) (h : Reads n S get) (first : Bool)
    (hit : first = true → alarm z.mask S ∨ F x y = true)
    (miss : first = false → ¬alarm z.mask S) :
    (controller z first get).out = (x,y) ∧ (controller z first get).work ≤ d+1 := by
  have u := snapshot e S s
  have v := (optimal e).1.2.2
  cases first
  · have a := walks s h z.negativeTree
    exact ⟨a.1.trans (u.2 (miss rfl)),Nat.succ_le_succ (a.2.trans v.2.1)⟩
  have a := walks s h z.positive
  exact ⟨a.1.trans (u.1 (hit rfl)),Nat.succ_le_succ (a.2.trans v.1.1)⟩
-- Bit width for explicit finite scores. A missing record has its own tag.
theorem bitWidth (b : ℕ) (h : ∀ i < n, w i < 2^b) :
    price w (range n) < 2^(b+(n.log2+1)) := by
  have u : price w (range n) ≤ ∑ _i ∈ range n, 2^b := by
    apply Finset.sum_le_sum
    exact fun i m => (h i (mem_range.mp m)).le
  rw [sum_const,card_range,nsmul_eq_mul] at u
  rw [pow_add,mul_comm]
  exact u.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity))
theorem boundedScore (b : ℕ) (h : ∀ i < n, w i < 2^b)
    (a : Cell n) (e : Entry n) (t : (fetch a (build n F w d).out).out = some e) :
    e.cost < 2^(b+(n.log2+1)) :=
  (scoreBound n w d F a e t).trans_lt (bitWidth b h)
#print axioms endToEnd
#print axioms boundedScore
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
