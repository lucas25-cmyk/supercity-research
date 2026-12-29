import Exchange
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
abbrev Key (n : ℕ) := Rect n × Marks n × Ix n
def bit : Layout Bool 2 :=
  ⟨fun b => if b then 1 else 0, by intro b;cases b <;> decide,
    by intro a b;cases a <;> cases b <;> decide⟩
def smallRadix (n : ℕ) :=
  let i := digit n
  let q := cart i i
  let f := cart bit i
  cart (cart q q) (cart (cart f f) i)
def addr (a : Key n) := (smallRadix n).idx a
theorem smallAddr (a : Key n) : addr a < 4*(n+2)^7 := by
  have h := (smallRadix n).bounded a
  convert h using 1
  ring
theorem oneAddr (a b : Key n) : addr a = addr b ↔ a=b :=
  ⟨(smallRadix n).injective _ _,congrArg addr⟩
def blank (n : ℕ) : Mem n := Array.replicate (4*(n+2)^7) none
def read (m : Mem n) (a : Key n) := m[addr a]?.join
def write (m : Mem n) (a : Key n) (v : Option (Record n)) :=
  m.setIfInBounds (addr a) v
def good (m : Mem n) := m.size = 4*(n+2)^7
theorem blankOK (n : ℕ) : good (blank n) := by simp [blank,good]
theorem blankRead (a : Key n) : read (blank n) a = none := by
  simp [read,blank,smallAddr]
theorem putRead {m : Mem n} (h : good m) (a b : Key n) (v : Option (Record n)) :
    read (write m a v) b = if a=b then v else read m b := by
  simp only [write,read,Array.getElem?_setIfInBounds,oneAddr,show m.size=_ from h,smallAddr,↓reduceIte]
  split <;> rfl
-- A candidate is offered to one address. Ties can be resolved locally.
abbrev Bid (n : ℕ) := Key n × Option (Record n)
def bid (m : Mem n) (b : Bid n) : Mem n :=
  write m b.1 (better Record.cost b.2 (read m b.1))
def Offered {I : Type} (f : I → Bid n) (xs : List I) (k : Key n) (z : Record n) :=
  ∃ i ∈ xs, f i = (k,some z)
def fill {I : Type} (f : I → Bid n) (xs : List I) : Mem n :=
  xs.foldr (fun i m => bid m (f i)) (blank n)
theorem fillGood {I : Type} (f : I → Bid n) (xs : List I) : good (fill f xs) := by
  induction xs with
  | nil => exact blankOK _
  | cons i l ih =>
    simp only [good,fill,List.foldr_cons,bid,write,Array.size_setIfInBounds]
    exact ih
def pickCell {I : Type} (f : I → Bid n) (k : Key n) (i : I) : Run (Option (Record n)) :=
  ⟨if (f i).1=k then (f i).2 else none,0⟩
theorem fillScan {I : Type} (f : I → Bid n) (xs : List I) (k : Key n) :
    read (fill f xs) k = (scan Record.cost (pickCell f k) xs).out := by
  induction xs with
  | nil => exact blankRead k
  | cons i l ih =>
    change read (bid (fill f l) (f i)) k = _
    rw [bid,putRead (fillGood ..)]
    simp only [scan,pickCell]
    by_cases z : (f i).1=k
    · rw [if_pos z,if_pos z,z];exact congrArg (better Record.cost _) ih
    rw [if_neg z,if_neg z]
    exact ih
theorem filled {I : Type} {f : I → Bid n} {xs : List I} {k : Key n} {z : Record n}
    (h : read (fill f xs) k = some z) : Offered f xs k z := by
  rw [fillScan] at h
  obtain ⟨i,u,a⟩ := scanSound h
  simp only [pickCell] at a
  split at a
  · exact ⟨i,u,Prod.ext (by assumption) a⟩
  contradiction
theorem fillBest {I : Type} {f : I → Bid n} {xs : List I} {k : Key n} {z : Record n}
    (h : Offered f xs k z) :
    ∃ v, read (fill f xs) k = some v ∧ v.cost ≤ z.cost := by
  obtain ⟨i,m,g⟩ := h
  rw [fillScan]
  exact scanBest Record.cost ⟨i,m,by simp [pickCell,g]⟩
#print axioms oneAddr
#print axioms fillScan
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
