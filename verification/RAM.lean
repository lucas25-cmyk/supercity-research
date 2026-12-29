import Controller
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

-- Row-major addresses. A radix code carries its bounds and injectivity proof.
structure Layout (α : Type) (m : ℕ) where
  idx : α → ℕ
  bounded : ∀ a, idx a < m
  injective : ∀ a b, idx a = idx b → a=b
def digit (n : ℕ) : Layout (Ix n) (n+2) :=
  ⟨Fin.val, fun i => i.isLt, fun _ _ => Fin.ext⟩
def cart {α β : Type} {j k : ℕ} (r : Layout α j) (t : Layout β k) :
    Layout (α × β) (j*k) where
  idx a := r.idx a.1 * k + t.idx a.2
  bounded a := by
    calc
      _ < (r.idx a.1+1)*k := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left (t.bounded _) _
      _ ≤ _ := Nat.mul_le_mul_right _ (r.bounded _)
  injective a b h := by
    have e (x y : α × β) (u : r.idx x.1 < r.idx y.1) :
        r.idx x.1*k+t.idx x.2 < r.idx y.1*k+t.idx y.2 := by
      have v := Nat.mul_le_mul_right k (show r.idx x.1+1 ≤ r.idx y.1 from u)
      rw [Nat.add_mul,one_mul] at v
      have := t.bounded x.2
      omega
    have p : r.idx a.1 = r.idx b.1 := by
      rcases lt_trichotomy (r.idx a.1) (r.idx b.1) with u | u | u
      · exact False.elim ((e a b u).ne h)
      · exact u
      exact False.elim ((e b a u).ne h.symm)
    rw [p] at h
    exact Prod.ext (r.injective _ _ p) (t.injective _ _ (Nat.add_left_cancel h))
def radix (n : ℕ) :=
  let i := digit n
  let q := cart i i
  cart (cart q q) (cart q (cart i q))
def addr (a : Cell n) := (radix n).idx a
theorem smallAddr (a : Cell n) : addr a < (n+2)^9 := by
  have h := (radix n).bounded a
  convert h using 1
  ring
theorem oneAddr (a b : Cell n) : addr a = addr b ↔ a=b :=
  ⟨(radix n).injective _ _,congrArg addr⟩

-- Contact words are n bits. Decoding is used in the proof only.
def decode (n m : ℕ) : Mask := (range n).filter (fun i => m.testBit i)
@[simp] theorem decoded (n m i : ℕ) : i ∈ decode n m ↔ i<n ∧ m.testBit i = true := by
  simp [decode]
theorem unionWord (n a b : ℕ) : decode n (a ||| b) = decode n a ∪ decode n b := by
  ext i
  simp only [decoded,mem_union,Nat.testBit_or,Bool.or_eq_true]
  tauto
def atom (i : Ix n) := if i.val<n then 2^i.val else 0
theorem atomWord (i : Ix n) : decode n (atom i) = little i := by
  ext j
  by_cases h : i.val < n
  · simp [atom,little,h,Nat.testBit_two_pow]; omega
  simp [atom,little,h]
structure Record (n : ℕ) where
  bits : ℕ
  tree : Tree n
  cost : ℕ
def unpack (z : Record n) : Entry n := ⟨decode n z.bits,z.tree,z.cost⟩
def fuse (c : Cut n) (l r : Record n) : Record n :=
  ⟨l.bits ||| r.bits, .fork c l.tree r.tree, l.cost+r.cost⟩
theorem projection (c : Cut n) (l r : Record n) :
    unpack (fuse c l r) = couple c (unpack l) (unpack r) := by
  simp only [fuse,unpack,unionWord,couple]
def joinSig (a b : Sig n) : Sig n :=
  (clip n (a.1.val+b.1.val),max a.2.1 b.2.1,max a.2.2 b.2.2)
theorem target {c : Cut n} {Q : Mask} (u : fits (low R c) P) (v : fits (high R c) Q) :
    sig n (P ∪ Q) = joinSig (sig n P) (sig n Q) := by
  rw [joinSig,sigCard (inBank u),sigCard (inBank v)]
  simp only [sig,card_union_of_disjoint (mergeFits u v).2,sup_union,Prod.mk.injEq,true_and]
  constructor <;> apply Fin.ext <;> simp [clip] <;> omega

abbrev Mem (n : ℕ) := Array (Option (Record n))
def blank (n : ℕ) : Mem n := Array.replicate ((n+2)^9) none
def read (m : Mem n) (a : Cell n) := m[addr a]?.join
def write (m : Mem n) (a : Cell n) (v : Option (Record n)) :=
  m.setIfInBounds (addr a) v
def good (m : Mem n) := m.size = (n+2)^9
theorem blankOK (n : ℕ) : good (blank n) := by simp [blank,good]
theorem blankRead (a : Cell n) : read (blank n) a = none := by
  simp [read,blank,smallAddr]
theorem putRead {m : Mem n} (h : good m) (a b : Cell n) (v : Option (Record n)) :
    read (write m a v) b = if a=b then v else read m b := by
  simp only [write,read,Array.getElem?_setIfInBounds,oneAddr,show m.size=_ from h,smallAddr,↓reduceIte]
  split <;> rfl
-- A candidate is offered to one address. Ties can be resolved locally.
abbrev Bid (n : ℕ) := Cell n × Option (Record n)
def bid (m : Mem n) (b : Bid n) : Mem n :=
  write m b.1 (better Record.cost b.2 (read m b.1))
def Offered {I : Type} (f : I → Bid n) (xs : List I) (k : Cell n) (z : Record n) :=
  ∃ i ∈ xs, f i = (k,some z)
def fill {I : Type} (f : I → Bid n) (xs : List I) : Mem n :=
  xs.foldr (fun i m => bid m (f i)) (blank n)
theorem fillGood {I : Type} (f : I → Bid n) (xs : List I) : good (fill f xs) := by
  induction xs with
  | nil => exact blankOK _
  | cons i l ih =>
    simp only [good,fill,List.foldr_cons,bid,write,Array.size_setIfInBounds]
    exact ih
def pickCell {I : Type} (f : I → Bid n) (k : Cell n) (i : I) : Run (Option (Record n)) :=
  ⟨if (f i).1=k then (f i).2 else none,0⟩
theorem fillScan {I : Type} (f : I → Bid n) (xs : List I) (k : Cell n) :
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
theorem filled {I : Type} {f : I → Bid n} {xs : List I} {k : Cell n} {z : Record n}
    (h : read (fill f xs) k = some z) : Offered f xs k z := by
  rw [fillScan] at h
  obtain ⟨i,u,a⟩ := scanSound h
  simp only [pickCell] at a
  split at a
  · exact ⟨i,u,Prod.ext (by assumption) a⟩
  contradiction
theorem fillBest {I : Type} {f : I → Bid n} {xs : List I} {k : Cell n} {z : Record n}
    (h : Offered f xs k z) :
    ∃ v, read (fill f xs) k = some v ∧ v.cost ≤ z.cost := by
  obtain ⟨i,m,g⟩ := h
  rw [fillScan]
  exact scanBest Record.cost ⟨i,m,by simp [pickCell,g]⟩
#print axioms oneAddr
#print axioms fillScan
#print axioms target
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
