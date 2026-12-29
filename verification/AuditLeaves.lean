import Forbidden
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
set_option maxHeartbeats 1800000

/-- A retained label must match the leaf's proposed answer. Only ambiguous
rectangles require an enumeration of their cells. -/
def checkedRegion (p : ℕ → ℕ → Bool) (a b c d : ℕ) : Region :=
  fun x y => a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d ∧ p x y

def leavesOK (p : ℕ → ℕ → Bool) (a b c d i j : ℕ) : Bool :=
  (b ≤ a+1 && d ≤ c+1) ||
    (List.range' a (b-a)).all fun x =>
      (List.range' c (d-c)).all fun y => !p x y || (x == i && y == j)

theorem leafSound {p : ℕ → ℕ → Bool} {a b c d i j : ℕ}
    (ok : leavesOK p a b c d i j) : Unique (checkedRegion p a b c d) := by
  simp only [leavesOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range',Bool.not_eq_true',beq_iff_eq] at ok
  rcases ok with ok|ok
  · intro x y u v h k
    unfold checkedRegion at *
    omega
  have h (x y) (s : checkedRegion p a b c d x y) : x=i ∧ y=j := by
    obtain ⟨l,r,t,u,v⟩ := s
    exact (ok x ⟨x-a,by omega,by omega⟩ y ⟨y-c,by omega,by omega⟩).resolve_left (by simp [v])
  intro x y u v s t
  obtain ⟨rfl,rfl⟩ := h x y s
  exact ⟨(h u v t).1.symm,(h u v t).2.symm⟩

inductive Reply where
  | stop (i j : ℕ)
  | x (k : ℕ) (l r : Reply)
  | y (k : ℕ) (l r : Reply)

def replay (p : ℕ → ℕ → Bool) (a b c d : ℕ) : ℕ → Reply → Bool
  | _, .stop i j => leavesOK p a b c d i j
  | 0, _ => false
  | e+1, .x k l r => replay p a (min b k) c d e l && replay p (max a k) b c d e r
  | e+1, .y k l r => replay p a b c (min d k) e l && replay p a b (max c k) d e r
theorem replySound {h : ℕ → ℕ → Bool} {a b c d e : ℕ} {s : Reply} (ok : replay h a b c d e s) :
    Axis e (checkedRegion h a b c d) := by
  induction e generalizing a b c d s with
  | zero =>
    cases s with
    | stop i j => exact .leaf (leafSound ok)
    | _ => simp [replay] at ok
  | succ e ih =>
    cases s with
    | stop i j => exact .leaf (leafSound ok)
    | x k l r =>
      simp only [replay,Bool.and_eq_true] at ok
      apply Axis.row k
      · apply restrictAxis (ih ok.1)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,lt_min j v,p,q,w⟩
      · apply restrictAxis (ih ok.2)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨max_le i v,j,p,q,w⟩
    | y k l r =>
      simp only [replay,Bool.and_eq_true] at ok
      apply Axis.col k
      · apply restrictAxis (ih ok.1)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,j,p,lt_min q v,w⟩
      · apply restrictAxis (ih ok.2)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,j,max_le p v,q,w⟩

def groupA (i : ℕ) : Bool := 95 ≤ i && i < 105
def groupB (i : ℕ) : Bool := 80 ≤ i && i < 112 && !groupA i
def keep (n : ℕ) (g : ℕ → Bool) (x y : ℕ) : Bool :=
  (x == n && y == n) || (x+y < n && !(x < n-1-y && g x && g (n-1-y)))
#print axioms replySound
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
