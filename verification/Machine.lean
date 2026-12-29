import Indexed
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

-- A finite instruction-set, direct-address, wide-word record RAM. Code has no
-- function-valued instructions. A tree is a persistent constructor reference.
structure Frame (n : ℕ) where
  saved : Mem n
  focus : Option (Record n)
  incumbent : Option (Result n)
  mini : Bool
def data (F : Field) (f : Frame n) := if f.mini then onMiss n f.focus else guardField n F
structure State (n : ℕ) where
  frame : Frame n
  src : Mem n
  dst : Mem n
  flag : Bool
  lhs : Option (Record n)
  rhs : Option (Record n)
def quiet (f : Frame n) (m a : Mem n) : State n := ⟨f,m,a,true,none,none⟩
def emptyState (n : ℕ) : State n := quiet ⟨#[],none,none,false⟩ #[] #[]
inductive Op (n : ℕ)
  | pushZero
  | guardPoint (x y : ℕ) (outside mismatch forced : Bool)
  | makeLeaf (g : Sig n) (admitSite : Bool)
  | readLeft (addr : ℕ)
  | readRight (addr : ℕ)
  | combine (c : Cut n)
  | compareCell (addr : ℕ)
  | commitCell (addr : ℕ)
  | exchange
  | preserve
  | focusCell (addr : ℕ)
  | compete (addr : ℕ)
abbrev Code (n : ℕ) := List (Op n)
def loadAt (m : Mem n) (j : ℕ) : Option (Record n) := m[j]?.join
def tick (F : Field) (w : ℕ → ℕ) (s : State n) : Op n → State n
  | .pushZero => {s with dst := s.dst.push none}
  | .guardPoint x y outside mismatch forced =>
    {s with flag := s.flag && (outside || !mismatch || !(data F s.frame x y || forced))}
  | .makeLeaf g allowed =>
    {s with lhs := if s.flag && allowed then some (seedVal w g) else none}
  | .readLeft j => {s with lhs := loadAt s.src j}
  | .readRight j => {s with rhs := loadAt s.src j}
  | .combine c => {s with lhs := meld c s.lhs s.rhs}
  | .compareCell j => {s with lhs := better Record.cost s.lhs (loadAt s.dst j)}
  | .commitCell j => quiet s.frame s.src (s.dst.setIfInBounds j s.lhs)
  | .exchange => quiet s.frame s.dst #[]
  | .preserve => quiet ⟨s.src,none,none,true⟩ #[] #[]
  | .focusCell j => quiet {s.frame with focus := loadAt s.frame.saved j} #[] #[]
  | .compete j =>
    let v := attach s.frame.focus (loadAt s.src j)
    quiet {s.frame with focus := none,incumbent := better resultCost v s.frame.incumbent} #[] #[]
def exec (F : Field) (w : ℕ → ℕ) (s : State n) (c : Code n) := c.foldl (tick F w) s
theorem catCode (F : Field) (w : ℕ → ℕ) (s : State n) (a b : Code n) :
    exec F w s (a++b) = exec F w (exec F w s a) b := List.foldl_append
theorem oneCode (F : Field) (w : ℕ → ℕ) (s : State n) (i : Op n) :
    exec F w s [i] = tick F w s i := rfl
-- The code generator resolves all input-independent comparisons on a point.
def forced (i : Seed n) (p : ℕ × ℕ) : Prop :=
  p.1 < i.1.2.1.val ∨ p.2 < i.1.2.2.val ∨ hits n (little i.2.1) p.1 p.2
instance (i : Seed n) (p : ℕ × ℕ) : Decidable (forced i p) := by unfold forced; infer_instance
def mismatch (i : Seed n) (p : ℕ × ℕ) := (i.2.2.1.val,i.2.2.2.val) ≠ p
instance (i : Seed n) (p : ℕ × ℕ) : Decidable (mismatch i p) := by unfold mismatch; infer_instance
def checkOp (i : Seed n) (p : ℕ × ℕ) : Op n :=
  .guardPoint p.1 p.2 (decide (¬inside i.1.1 p.1 p.2)) (decide (mismatch i p)) (decide (forced i p))
def hitOK (G : Field) (i : Seed n) (p : ℕ × ℕ) :=
  region G i.1.1 i.1.2 (little i.2.1) p.1 p.2 → (i.2.2.1.val,i.2.2.2.val) = p
instance (G : Field) (i : Seed n) (p : ℕ × ℕ) : Decidable (hitOK G i p) := by
  unfold hitOK; infer_instance
def flagState (f : Frame n) (m a : Mem n) (b : Bool) : State n := ⟨f,m,a,b,none,none⟩
theorem checkOne (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n)
    (i : Seed n) (p : ℕ × ℕ) (b : Bool) :
    tick F w (flagState f m a b) (checkOp i p) =
      flagState f m a (b && decide (hitOK (data F f) i p)) := by
  simp only [tick,checkOp,flagState,State.mk.injEq,true_and,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [hitOK,mismatch,forced,region]
  tauto
def validGrid (G : Field) (i : Seed n) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, hitOK G i p
instance (G : Field) (i : Seed n) (ps : List (ℕ × ℕ)) : Decidable (validGrid G i ps) := by
  unfold validGrid; infer_instance
theorem checkAll (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n)
    (i : Seed n) (ps : List (ℕ × ℕ)) (b : Bool) :
    exec F w (flagState f m a b) (ps.map (checkOp i)) =
      flagState f m a (b && decide (validGrid (data F f) i ps)) := by
  induction ps generalizing b with
  | nil => simp [exec,validGrid]
  | cons p ps ih =>
    change exec F w (tick F w (flagState f m a b) (checkOp i p)) (ps.map (checkOp i)) = _
    rw [checkOne,ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [validGrid,and_assoc]
theorem gridExact (G : Field) (i : Seed n) :
    (validGrid G i (points n) ∧ fits i.1.1 (little i.2.1)) ↔
    leafTest G (seedKey i) (little i.2.1) i.2 := by
  simp only [validGrid,points,leafTest,seedKey,true_and,eq_self]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨k,fun x a y b => ?_⟩
    exact h (x,y) (List.mem_product.mpr ⟨List.mem_range.mpr (mem_range.mp a),
      List.mem_range.mpr (mem_range.mp b)⟩)
  rintro ⟨k,h⟩
  refine ⟨?_,k⟩
  rintro ⟨x,y⟩ p
  obtain ⟨a,b⟩ := List.mem_product.mp p
  exact h x (mem_range.mpr (List.mem_range.mp a)) y (mem_range.mpr (List.mem_range.mp b))
def seedCode (i : Seed n) : Code n :=
  (points n).map (checkOp i) ++
    [.makeLeaf i.2 (decide (fits i.1.1 (little i.2.1))),.compareCell (addr (seedKey i)),
     .commitCell (addr (seedKey i))]
def moveCode (i : Combine n) : Code n :=
  [.readLeft (addr (loKey i)),.readRight (addr (hiKey i)),.combine i.2.1,
   .compareCell (addr (dest i)),.commitCell (addr (dest i))]
theorem seedExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n) (i : Seed n) :
    exec F w (quiet f m a) (seedCode i) = quiet f m (bid a (seed (data F f) w i)) := by
  rw [seedCode,catCode,show quiet f m a=flagState f m a true from rfl,checkAll]
  simp only [exec,List.foldl_cons,List.foldl_nil,tick,flagState,Bool.true_and,Bool.and_eq_true,
    decide_eq_true_eq,gridExact]
  rfl
theorem moveExec (F : Field) (w : ℕ → ℕ) (f : Frame n) (m a : Mem n) (i : Combine n) :
    exec F w (quiet f m a) (moveCode i) = quiet f m (bid a (scatter m i)) := rfl
#print axioms seedExec
#print axioms moveExec
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
