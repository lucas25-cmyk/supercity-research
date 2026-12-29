import Switching
import Savings
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
set_option maxHeartbeats 2400000
-- True is the hit envelope. False includes the empty label for 77 sites.
def inside (hit : Bool) (x y : ℕ) : Bool :=
  if hit then decide (x+y<112 ∧ (x<9 ∨ y<32)) else decide (x+y<77)
def window (hit : Bool) (a b c d : ℕ) : Region := fun x y =>
  a≤x ∧ x<b ∧ c≤y ∧ y<d ∧ (inside hit x y = true ∨ (hit=false ∧ x=77 ∧ y=77))
def endOK (hit : Bool) (a b c d : ℕ) : Bool :=
  !(a+1 < b && c < d && inside hit (a+1) c) &&
  !(c+1 < d && a < b && inside hit a (c+1)) &&
  !( !hit && a ≤ 77 && 77 < b && c ≤ 77 && 77 < d && inside hit a c)
theorem endSound {hit : Bool} {a b c d : ℕ} (ok : endOK hit a b c d) :
    Unique (window hit a b c d) := by
  intro x y u v h k
  cases hit <;> simp [window,endOK,inside] at h k ok <;> omega
inductive Search where
  | stop
  | x (k : ℕ) (l r : Search)
  | y (k : ℕ) (l r : Search)
def verify (h : Bool) (a b c d : ℕ) : ℕ → Search → Bool
  | _, .stop => endOK h a b c d
  | 0, _ => false
  | e+1, .x k l r => verify h a (min b k) c d e l && verify h (max a k) b c d e r
  | e+1, .y k l r => verify h a b c (min d k) e l && verify h a b (max c k) d e r
theorem checked {h : Bool} {a b c d e : ℕ} {s : Search} (ok : verify h a b c d e s) :
    Axis e (window h a b c d) := by
  induction e generalizing a b c d s with
  | zero =>
    cases s with
    | stop => exact .leaf (endSound ok)
    | _ => simp [verify] at ok
  | succ e ih =>
    cases s with
    | stop => exact .leaf (endSound ok)
    | x k l r =>
      simp only [verify,Bool.and_eq_true] at ok
      apply Axis.row k
      · apply restrictAxis (ih ok.1)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,lt_min j v,p,q,w⟩
      · apply restrictAxis (ih ok.2)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨max_le i v,j,p,q,w⟩
    | y k l r =>
      simp only [verify,Bool.and_eq_true] at ok
      apply Axis.col k
      · apply restrictAxis (ih ok.1)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,j,p,lt_min q v,w⟩
      · apply restrictAxis (ih ok.2)
        rintro x y ⟨⟨i,j,p,q,w⟩,v⟩
        exact ⟨i,j,max_le p v,q,w⟩

-- Lift every question. Each original leaf leaves two blocks of size at most 2^t.
theorem refineTree {A : Region} {d : ℕ} (s : Axis d A) (t : ℕ) :
    Axis (2*t+d) (fun x y => A (x/2^t) (y/2^t)) := by
  have pos := Nat.two_pow_pos t
  induction s with
  | @leaf d A uniq =>
    by_cases e : ∃ x y, A x y
    · obtain ⟨a,b,h⟩ := e
      rw [show 2*t+d=(t+d)+t by omega]
      apply axis (box false 0 _ _ _ (a*2^t) (b*2^t) ?_)
      intro x y w
      obtain ⟨u,v⟩ := uniq _ _ _ _ w h
      subst a b
      have lx := Nat.div_mul_le_self x (2^t)
      have ly := Nat.div_mul_le_self y (2^t)
      have ux := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (x/2^t))
      have uy := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (y/2^t))
      rw [Nat.succ_mul] at ux uy
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right t d)
      exact ⟨lx,by omega,ly,uy⟩
    · exact .leaf fun _ _ _ _ z _ => False.elim (e ⟨_,_,z⟩)
  | row k _ _ l r =>
    apply Axis.row (k*2^t)
    · exact restrictAxis l fun _ _ z => ⟨z.1,(Nat.div_lt_iff_lt_mul pos).mpr z.2⟩
    · exact restrictAxis r fun _ _ z => ⟨z.1,Nat.le_of_not_gt fun h =>
        (Nat.not_lt_of_le z.2) ((Nat.div_lt_iff_lt_mul pos).mp h)⟩
  | col k _ _ l r =>
    apply Axis.col (k*2^t)
    · exact restrictAxis l fun _ _ z => ⟨z.1,(Nat.div_lt_iff_lt_mul pos).mpr z.2⟩
    · exact restrictAxis r fun _ _ z => ⟨z.1,Nat.le_of_not_gt fun h =>
        (Nat.not_lt_of_le z.2) ((Nat.div_lt_iff_lt_mul pos).mp h)⟩
#print axioms checked
#print axioms refineTree
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
