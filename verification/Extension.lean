import Uniform
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

variable {A : Region} {x y : ℕ}
def addPoint (A : Region) (x y : ℕ) : Region :=
  fun i j => A i j ∨ i=x ∧ j=y
theorem reunite (c : Cut n) (u : Axis d (below A c)) (v : Axis d (above A c)) :
    Axis (d+1) A := by
  rcases c with ⟨_|_,k⟩
  · exact .col k.val u v
  exact .row k.val u v
def expands (A : Region) (d : ℕ) (x y : ℕ) := Axis d (addPoint A x y)
theorem extRule (bd : ∀ i j, A i j → i≤n ∧ j≤n) (bx : x≤n) (byy : y≤n) :
    expands A (d+1) x y ↔
    ∃ c : Cut n,
      (valAt c.1 x y < c.2.val ∧ expands (below A c) d x y ∧ Axis d (above A c)) ∨
      (c.2.val ≤ valAt c.1 x y ∧ Axis d (below A c) ∧ expands (above A c) d x y) := by
  have b : ∀ i j, addPoint A x y i j → i≤n ∧ j≤n := by
    rintro i j (u|⟨rfl,rfl⟩)
    · exact bd i j u
    exact ⟨bx,byy⟩
  have lo (c : Cut n) (p : valAt c.1 x y < c.2.val) :
      below (addPoint A x y) c = addPoint (below A c) x y ∧
      above (addPoint A x y) c = above A c := by
    constructor <;> funext i j <;> apply propext <;>
      by_cases a : i=x <;> by_cases q : j=y <;>
      simp [below,above,addPoint,a,q,p,not_le.mpr p]
  have hi (c : Cut n) (p : c.2.val ≤ valAt c.1 x y) :
      below (addPoint A x y) c = below A c ∧
      above (addPoint A x y) c = addPoint (above A c) x y := by
    constructor <;> funext i j <;> apply propext <;>
      by_cases a : i=x <;> by_cases q : j=y <;>
      simp [below,above,addPoint,a,q,p,not_lt.mpr p]
  constructor
  · intro h
    obtain ⟨c,r,s⟩ := branch b h
    refine ⟨c,?_⟩
    rcases lt_or_ge (valAt c.1 x y) c.2.val with t|t
    · rw [(lo c t).1] at r
      rw [(lo c t).2] at s
      exact Or.inl ⟨t,r,s⟩
    rw [(hi c t).1] at r
    rw [(hi c t).2] at s
    exact Or.inr ⟨t,r,s⟩
  rintro ⟨c,⟨p,r,s⟩|⟨p,r,s⟩⟩
  · exact reunite c (by rw [(lo c p).1];exact r) (by rw [(lo c p).2];exact s)
  exact reunite c (by rw [(hi c p).1];exact r) (by rw [(hi c p).2];exact s)
theorem spare (h : Axis d A) (x y : ℕ) : expands A (d+1) x y := by
  unfold expands
  induction h with
  | @leaf d A h =>
    by_cases z : ∃ i j, A i j
    · obtain ⟨a,b,m⟩ := z
      have either (u v : ℕ) (t : addPoint A x y u v) : (u=a ∧ v=b) ∨ (u=x ∧ v=y) :=
        t.imp (fun p => h _ _ _ _ p m) id
      by_cases e : a=x
      · apply Axis.col (min b y + 1)
        all_goals
          apply Axis.leaf
          rintro i j k l ⟨r,f⟩ ⟨s,g⟩
          have := either i j r
          have := either k l s
          omega
      apply Axis.row (min a x + 1)
      all_goals
        apply Axis.leaf
        rintro i j k l ⟨r,f⟩ ⟨s,g⟩
        have := either i j r
        have := either k l s
        omega
    apply Axis.leaf
    rintro i j k l (p|⟨rfl,rfl⟩) (q|⟨rfl,rfl⟩)
    · exact False.elim (z ⟨_,_,p⟩)
    · exact False.elim (z ⟨_,_,p⟩)
    · exact False.elim (z ⟨_,_,q⟩)
    exact ⟨rfl,rfl⟩
  | row k _ _ il ir =>
    exact .row k (restrictAxis il (fun _ _ t => t.1.imp_left (fun p => ⟨p,t.2⟩)))
      (restrictAxis ir (fun _ _ t => t.1.imp_left (fun p => ⟨p,t.2⟩)))
  | col k _ _ il ir =>
    exact .col k (restrictAxis il (fun _ _ t => t.1.imp_left (fun p => ⟨p,t.2⟩)))
      (restrictAxis ir (fun _ _ t => t.1.imp_left (fun p => ⟨p,t.2⟩)))
#print axioms extRule
#print axioms spare
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
