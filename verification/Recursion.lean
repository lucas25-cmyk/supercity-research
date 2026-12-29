import Programs
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

def couple (c : Cut n) (L H : Entry n) : Entry n :=
  ⟨L.mask ∪ H.mask, .fork c L.tree H.tree, L.cost+H.cost⟩
def assemble (c : Cut n) (s : Sig n) : Option (Entry n) → Option (Entry n) → Option (Entry n)
  | some l, some r =>
    if sig n (l.mask ∪ r.mask) = s then some (couple c l r) else none
  | _,_ => none
def tryStep (T : Book n) (a : Cell n) (g : Cut n × Sig n × Sig n) : Run (Option (Entry n)) :=
  let l := fetch (low a.1 g.1,extend a.2.1 g.1 g.2.2,g.2.1) T
  let r := fetch (high a.1 g.1,a.2.1,g.2.2) T
  ⟨assemble g.1 a.2.2 l.out r.out,l.work+r.work+80*(n+2)^2⟩
def nextLayer (T : Book n) : Run (Book n) :=
  tab (fun a => scan Entry.cost (tryStep T a) (steps n)) (cells n)
def build (n : ℕ) (F : Field) (w : ℕ → ℕ) : ℕ → Run (Book n)
  | 0 => init n F w
  | d+1 => seqRun (build n F w d) nextLayer
variable {T : Book n}
theorem coupled {c : Cut n} {a b : Sig n} {L H : Entry n}
    (l : OK F w d (low R c) (extend E c b) a L)
    (r : OK F w d (high R c) E b H)
    (e : sig n (L.mask ∪ H.mask) = s) :
    OK F w (d+1) R E s (couple c L H) := by
  obtain ⟨p,_,m,t⟩ := l
  obtain ⟨q,k,j,u⟩ := r
  have g := mergeFits p q
  refine ⟨g.1,e,?_,joinCorrect (c:=c) ?_ ?_⟩
  · simp only [couple,m,j,price,sum_union g.2]
  · simp only [couple,lowImage F E L.mask q,k]
    exact t
  simp only [couple,highImage F E H.mask p]
  exact u
theorem stepSound (h : ExactTable F w d T) (g : Cut n × Sig n × Sig n)
    (z : Entry n) (e : (tryStep T (R,E,s) g).out = some z) :
    OK F w (d+1) R E s z := by
  rcases g with ⟨c,a,b⟩
  simp only [tryStep] at e
  cases l : (fetch (low R c,extend E c b,a) T).out with
  | none => simp [l,assemble] at e
  | some L =>
    cases r : (fetch (high R c,E,b) T).out with
    | none => simp [l,r,assemble] at e
    | some H =>
      simp only [l,r,assemble] at e
      split at e
      · cases e
        exact coupled (h.1 _ _ _ _ l) (h.1 _ _ _ _ r) (by assumption)
      contradiction
theorem stepComplete (h : ExactTable F w d T) (p : fits R P)
    (m : Axis (d+1) (region F R E P)) :
    ∃ z, Builds (tryStep T (R,E,sig n P)) (steps n) z ∧ z.cost ≤ price w P := by
  obtain ⟨c,a,b⟩ := branch (n:=n) (fun _ _ => bounded) m
  obtain ⟨U,V,u,v,rfl⟩ := splitMask c p
  rw [lowImage F E U v] at a
  rw [highImage F E V u] at b
  obtain ⟨L,l,lo⟩ := h.2 _ _ _ u a
  obtain ⟨H,r,hi⟩ := h.2 _ _ _ v b
  have z := h.1 _ _ _ _ l
  have t := h.1 _ _ _ _ r
  have k := sigJoin z.1 t.1 u v z.2.1 t.2.1
  refine ⟨couple c L H,⟨(c,sig n U,sig n V),allSteps ..,?_⟩,?_⟩
  · simp only [tryStep,l,r,assemble,if_pos k]
  unfold price
  rw [sum_union (mergeFits u v).2]
  exact Nat.add_le_add lo hi
theorem nextExact (h : ExactTable F w d T) : ExactTable F w (d+1) (nextLayer T).out := by
  constructor
  · intro R E s z e
    rw [nextLayer,fetchTab _ (allCells _)] at e
    obtain ⟨g,_,k⟩ := scanSound e
    exact stepSound h g z k
  intro R E P p a
  obtain ⟨z,f,q⟩ := stepComplete h p a
  rw [nextLayer,fetchTab _ (allCells _)]
  obtain ⟨v,i,k⟩ := scanBest Entry.cost f
  exact ⟨v,i,k.trans q⟩
theorem exactBuild (n d : ℕ) (F : Field) (w : ℕ → ℕ) :
    ExactTable F w d (build n F w d).out := by
  induction d with
  | zero => exact baseExact n F w
  | succ d ih => exact nextExact ih
#print axioms baseExact
#print axioms nextExact
#print axioms exactBuild
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
