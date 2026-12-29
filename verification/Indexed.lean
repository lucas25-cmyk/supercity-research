import Scatter
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

structure Result (n : ℕ) where
  hit : Record n
  miss : Tree n
def resultCost (z : Result n) := z.hit.cost
def design (z : Result n) : Design n :=
  ⟨decode n z.hit.bits,z.hit.tree,z.miss,z.hit.cost⟩
def noField (n word : ℕ) : Field := fun x y =>
  decide ((x=n ∧ y=n) ∨ (x+y<n ∧ word.testBit x = false ∧ word.testBit (n-1-y) = false))
theorem noFieldEq (n word : ℕ) : noField n word = negative n (decode n word) := by
  funext x y
  simp only [noField,negative,misses,decoded]
  apply decide_eq_decide.mpr
  by_cases t : x+y<n
  · have a : x<n := by omega
    have b : n-1-y<n := by omega
    simp [a,b]
  simp [t]
def onMiss (n : ℕ) (a : Option (Record n)) : Field :=
  noField n ((a.map Record.bits).getD 0)
def attach : Option (Record n) → Option (Record n) → Option (Result n)
  | some a,some b => some ⟨a,b.tree⟩
  | _,_ => none
def lookupDesign (w : ℕ → ℕ) (d : ℕ) (m : Mem n) (s : Sig n) : Option (Result n) :=
  let a := read m (top s)
  attach a (read (dense (onMiss n a) n w true d) (top (Z n)))
def finish (w : ℕ → ℕ) (d : ℕ) (m : Mem n) :=
  (scan resultCost (fun s => ⟨lookupDesign w d m s,0⟩) (signs n)).out
def fast (F : Field) (n : ℕ) (w : ℕ → ℕ) (h : ℕ) :=
  let t := min h (limit n)
  finish w t (dense (guardField n F) n w false t)
variable {m : Mem n}
theorem lookupSound (h : Accurate (guardField n F) w d false m) (s : Sig n)
    (z : Result n) (e : lookupDesign w d m s = some z) : Valid F w d (design z) := by
  simp only [lookupDesign] at e
  cases t : read m (top s) with
  | none => simp [t,attach] at e
  | some a =>
    obtain ⟨p,_,j,u⟩ := h.1 _ _ _ _ t
    rw [topHit] at u
    rw [t] at e
    cases b : read (dense (onMiss n (some a)) n w true d) (top (Z n)) with
    | none => simp [b,attach] at e
    | some v =>
      rw [b,attach] at e
      cases e
      obtain ⟨q,l,_,r⟩ := (denseExact (onMiss n (some a)) w n d true).1 _ _ _ _ b
      have zc := sigCard (inBank q)
      rw [l,Z,sigCard (n:=n) (empty_subset _),card_empty] at zc
      have v0 : (unpack v).mask=∅ := card_eq_zero.mp zc.symm
      rw [v0,show onMiss n (some a) = negative n (decode n a.bits) from noFieldEq ..,
        topMiss] at r
      exact ⟨inBank p,j,u,r⟩
theorem atRoot (h : Accurate (guardField n F) w d false m)
    (p : P ⊆ range n) (u : robust F n d P) :
    ∃ z, finish w d m = some z ∧ resultCost z ≤ price w P := by
  obtain ⟨a,t,j⟩ := h.2 _ (zeroEdge n) _ (by simp) (topFits p) (by rw [topHit]; exact u.1)
  obtain ⟨q,l,_,_⟩ := h.1 _ _ _ _ t
  have eq : (unpack a).mask.card=P.card := by rw [←sigCard (inBank q),l,sigCard p]
  have r : Axis d (misses n (unpack a).mask) := by
    rw [compress (inBank q),eq,←compress p]
    exact u.2
  have ok : Axis d (region (onMiss n (some a)) (whole n) (zeroEdge n) ∅) := by
    rw [show onMiss n (some a) = negative n (decode n a.bits) from noFieldEq ..,topMiss]
    exact r
  obtain ⟨v,k,_⟩ := (denseExact _ w n d true).2 _ _ _ (by simp) (topFits (empty_subset _)) ok
  have f : lookupDesign w d m (sig n P) = some ⟨a,v.tree⟩ := by
    simp only [lookupDesign,top,Z,t,k,attach]
  obtain ⟨b,x,y⟩ := scanBest resultCost (f:=fun s => ⟨lookupDesign w d m s,0⟩)
    (a:=⟨a,v.tree⟩) ⟨_,allSigns _,f⟩
  exact ⟨b,x,y.trans j⟩
theorem fastSound {z : Result n} (e : fast F n w d = some z) :
    Valid F w d (design z) ∧ ∀ P, P ⊆ range n → robust F n d P → resultCost z ≤ price w P := by
  have h := denseExact (guardField n F) w n (min d (limit n)) false
  obtain ⟨s,_,t⟩ := scanSound e
  obtain ⟨g,u,⟨r,b⟩,⟨k,l⟩⟩ := lookupSound h s z t
  refine ⟨⟨g,u,⟨by omega,b⟩,⟨by omega,l⟩⟩,?_⟩
  intro Q q a
  obtain ⟨v,f,p⟩ := atRoot h q (cap a)
  rw [show v=z from Option.some.inj (f.symm.trans e)] at p
  exact p
theorem fastNone (F : Field) (n d : ℕ) (w : ℕ → ℕ) :
    fast F n w d = none ↔ ¬∃ P, P ⊆ range n ∧ robust F n d P := by
  constructor
  · rintro e ⟨P,p,h⟩
    obtain ⟨_,a,_⟩ := atRoot (denseExact _ w _ _ false) p (cap h)
    cases e.symm.trans a
  intro t
  cases e : fast F n w d with
  | none => rfl
  | some z =>
    have h := (fastSound e).1
    exact False.elim (t ⟨_,h.1,feasible h⟩)
theorem sameOptimum {z : Result n} {a : Design n} (e : fast F n w d = some z)
    (u : (optimize F n w d).out = some a) : resultCost z = a.cost := by
  obtain ⟨h,b⟩ := fastSound e
  obtain ⟨v,c⟩ := optimal u
  exact le_antisymm ((b _ v.1 (feasible v)).trans v.2.1.ge)
    ((c _ h.1 (feasible h)).trans h.2.1.ge)
#print axioms fastSound
#print axioms fastNone
#print axioms sameOptimum
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
