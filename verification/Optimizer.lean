import Recursion
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

def whole (n : ℕ) : Rect n :=
  ((clip n 0,clip n (n+1)),(clip n 0,clip n (n+1)))
def zeroEdge (n : ℕ) : Pair n := (clip n 0,clip n 0)
def top (s : Sig n) : Cell n := (whole n,zeroEdge n,s)
def dark : Field := fun _ _ => false
instance (n : ℕ) (P : Mask) (x y : ℕ) : Decidable (misses n P x y) := by
  unfold misses; infer_instance
def negative (n : ℕ) (P : Mask) : Field := fun x y => decide (misses n P x y)
theorem full (x y n : ℕ) : inside (whole n) x y ↔ x ≤ n ∧ y ≤ n := by
  simp [inside,whole,clip]; omega
theorem topFits (h : P ⊆ range n) : fits (whole n) P := by
  intro i u
  have v := mem_range.mp (h u)
  exact ⟨v,(full ..).mpr (by omega)⟩
def positive (F : Field) (n : ℕ) (P : Mask) : Region :=
  fun x y => (worlds n x y ∧ F x y = true) ∨ hits n P x y
instance (n x y : ℕ) : Decidable (worlds n x y) := by unfold worlds; infer_instance
def guardField (n : ℕ) (F : Field) : Field := fun x y => decide (worlds n x y) && F x y
def robust (F : Field) (n h : ℕ) (P : Mask) :=
  Axis h (positive F n P) ∧ Axis h (misses n P)
theorem ordinary (n h : ℕ) (P : Mask) : robust dark n h P ↔ wired n h P := by
  have t : positive dark n P = hits n P := by funext x y; simp [positive,dark]
  rw [robust,t,wired]
theorem topHit (F : Field) (n : ℕ) (P : Mask) :
    region (guardField n F) (whole n) (zeroEdge n) P = positive F n P := by
  funext x y; apply propext
  simp [region,guardField,zeroEdge,clip,full,positive]
  intro u
  rcases u with ⟨t,_⟩|⟨i,_,a,b⟩
  · unfold worlds at t; omega
  omega
theorem topMiss (n : ℕ) (P : Mask) :
    region (negative n P) (whole n) (zeroEdge n) ∅ = misses n P := by
  funext x y; apply propext
  simp [region,negative,zeroEdge,clip,full,hits,misses]
  omega
structure Design (n : ℕ) where
  mask : Mask
  positive : Tree n
  negativeTree : Tree n
  cost : ℕ
def Valid (F : Field) (w : ℕ → ℕ) (h : ℕ) (z : Design n) : Prop :=
  z.mask ⊆ range n ∧ z.cost = price w z.mask ∧
  Correct h (positive F n z.mask) z.positive ∧ Correct h (misses n z.mask) z.negativeTree
theorem feasible {z : Design n} (h : Valid F w d z) : robust F n d z.mask :=
  ⟨correctAxis h.2.2.1,correctAxis h.2.2.2⟩
def second (w : ℕ → ℕ) (d : ℕ) (e : Entry n) : Run (Option (Design n)) :=
  seqRun (build n (negative n e.mask) w d) fun T =>
    let v := fetch (top (sig n ∅)) T
    ⟨v.out.map (fun f => ⟨e.mask,e.tree,f.tree,e.cost⟩),v.work+5⟩
def trial (w : ℕ → ℕ) (d : ℕ) (T : Book n) (s : Sig n) : Run (Option (Design n)) :=
  seqRun (fetch (top s) T) fun o =>
    match o with
    | none => ⟨none,1⟩
    | some e => second w d e
def raw (F : Field) (n : ℕ) (w : ℕ → ℕ) (d : ℕ) : Run (Option (Design n)) :=
  seqRun (build n (guardField n F) w d) fun T => scan Design.cost (trial w d T) (signs n)
theorem rawSound {z : Design n} (e : (raw F n w d).out = some z) :
    Valid F w d z := by
  simp only [raw,seqRun] at e
  obtain ⟨s,_,t⟩ := scanSound e
  simp only [trial,seqRun] at t
  cases u : (fetch (top s) (build n (guardField n F) w d).out).out with
  | none => simp [u] at t
  | some a =>
    obtain ⟨hp,_,hc,ht⟩ := (exactBuild n d (guardField n F) w).1 _ _ _ _ u
    rw [topHit] at ht
    simp only [u,second,seqRun,Option.map_eq_some_iff] at t
    obtain ⟨b,g,rfl⟩ := t
    obtain ⟨pq,sq,_,hq⟩ := (exactBuild n d (negative n a.mask) w).1 _ _ _ _ g
    have k := sigCard (inBank pq)
    rw [sq,sigCard (n:=n) (empty_subset _),card_empty] at k
    rw [card_eq_zero.mp k.symm,topMiss] at hq
    exact ⟨inBank hp,hc,ht,hq⟩
theorem rawComplete (w : ℕ → ℕ) (p : P ⊆ range n) (m : robust F n d P) :
    ∃ z, (raw F n w d).out = some z ∧ z.cost ≤ price w P := by
  have e := exactBuild n d (guardField n F) w
  obtain ⟨a,u,k⟩ := e.2 _ (zeroEdge n) _ (topFits p) (by rw [topHit];exact m.1)
  obtain ⟨q,v,_,_⟩ := e.1 _ _ _ _ u
  have size : a.mask.card = P.card := by rw [←sigCard (inBank q),v,sigCard p]
  have h : Axis d (misses n a.mask) := by
    rw [compress (inBank q),size,←compress p]
    exact m.2
  obtain ⟨b,c,_⟩ := (exactBuild n d (negative n a.mask) w).2 _ (zeroEdge n) _
    (topFits (empty_subset _)) (by rw [topMiss];exact h)
  let z : Design n := ⟨a.mask,a.tree,b.tree,a.cost⟩
  have t : (trial w d (build n (guardField n F) w d).out (sig n P)).out = some z := by
    simp only [trial,seqRun,top,u,second,c,Option.map_some,z]
  obtain ⟨r,s,l⟩ := scanBest Design.cost (f:=trial w d (build n (guardField n F) w d).out) (a:=z)
    ⟨_,allSigns _,t⟩
  exact ⟨r,s,l.trans k⟩
def limit (n : ℕ) := (n.log2+1)+(n.log2+1)
def optimize (F : Field) (n : ℕ) (w : ℕ → ℕ) (h : ℕ) := raw F n w (min h (limit n))
theorem cap (m : robust F n d P) : robust F n (min d (limit n)) P := by
  by_cases t : d ≤ limit n
  · rwa [min_eq_left t]
  rw [min_eq_right (le_of_not_ge t)]
  have a := axis (box false n (n.log2+1) (n.log2+1) (worlds n) 0 0 (by
    intro x y u
    have := Nat.lt_log2_self (n:=n)
    unfold worlds at u; omega))
  constructor
  · apply restrictAxis a
    rintro x y (⟨p,_⟩|⟨i,_,g,b⟩)
    · exact p
    exact Or.inl (by omega)
  apply restrictAxis a
  rintro x y (b|⟨v,_⟩)
  · exact Or.inr b
  exact Or.inl v
theorem optimal {z : Design n} (a : (optimize F n w d).out = some z) :
    Valid F w d z ∧ ∀ P, P ⊆ range n → robust F n d P → z.cost ≤ price w P := by
  obtain ⟨p,g,⟨v,u⟩,⟨l,t⟩⟩ := rawSound a
  refine ⟨⟨p,g,⟨by omega,u⟩,⟨by omega,t⟩⟩,?_⟩
  intro P h m
  obtain ⟨r,e,f⟩ := rawComplete w h (cap m)
  rw [show r = z from Option.some.inj (e.symm.trans a)] at f
  exact f
theorem impossible (n : ℕ) (w : ℕ → ℕ) (d : ℕ) :
    (optimize F n w d).out = none ↔ ¬∃ P, P ⊆ range n ∧ robust F n d P := by
  constructor
  · rintro e ⟨P,h,m⟩
    obtain ⟨r,t,_⟩ := rawComplete w h (cap m)
    cases e.symm.trans t
  intro g
  cases e : (optimize F n w d).out with
  | none => rfl
  | some z =>
    have h := (optimal e).1
    exact False.elim (g ⟨z.mask,h.1,feasible h⟩)
theorem snapshot {z : Design n} (e : (optimize F n w d).out = some z)
    (S : ℕ → Prop) {x y : ℕ} (u : spans n S x y) :
    (alarm z.mask S ∨ F x y = true → reply z.positive x y = (x,y)) ∧
    (¬alarm z.mask S → reply z.negativeTree x y = (x,y)) := by
  have h := (optimal e).1.2.2
  have v : worlds n x y := by
    rcases u with ⟨a,b,_⟩|⟨g,_⟩
    · exact Or.inr ⟨a,b⟩
    exact Or.inl g
  exact ⟨fun t => h.1.2 _ _ (t.elim (fun a => Or.inr ((hitImage ..).mpr ⟨S,u,a⟩))
      (fun b => Or.inl ⟨v,b⟩)),
    fun t => h.2.2 _ _ ((missImage ..).mpr ⟨S,u,t⟩)⟩
theorem necessary (h : robust F n d P) : wired n d P :=
  ⟨restrictAxis h.1 (fun _ _ t => Or.inr t),h.2⟩
theorem thinning (p : P ⊆ range n) (h : robust F n d P) (Q : Mask) (q : Q ⊆ P) :
    robust F n d Q ↔ Axis d (worlds (n-Q.card)) := by
  refine ⟨fun u => (compress (q.trans p)).mp u.2, fun u => ⟨?_,(compress (q.trans p)).mpr u⟩⟩
  apply restrictAxis h.1
  rintro x y (g|⟨i,m,b⟩)
  · exact Or.inl g
  exact Or.inr ⟨i,q m,b⟩
theorem noiseless {z : Design n} (e : (optimize dark n w d).out = some z) :
    wired n d z.mask ∧ ∀ P, P ⊆ range n → wired n d P → z.cost ≤ price w P :=
  ⟨(ordinary ..).mp (feasible (optimal e).1),
   fun _ p h => (optimal e).2 _ p ((ordinary ..).mpr h)⟩
#print axioms noiseless
#print axioms thinning
#print axioms rawSound
#print axioms rawComplete
#print axioms optimal
#print axioms impossible
#print axioms snapshot
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
