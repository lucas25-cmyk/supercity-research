import SmallLayer
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
def pin (k : Ix n) : Key n := (whole n,initial n false,k)
def baseKey (n : ℕ) : Key n := (whole n,initial n true,count n ∅)
def lookupDesign (w : ℕ → ℕ) (d : ℕ) (m : Mem n) (s : Ix n) : Option (Result n) :=
  let a := read m (pin s)
  attach a (read (dense (onMiss n a) n w true d) (baseKey n))
def finish (w : ℕ → ℕ) (d : ℕ) (m : Mem n) :=
  (scan resultCost (fun s => ⟨lookupDesign w d m s,0⟩) (digits n)).out
def fast (F : Field) (n : ℕ) (w : ℕ → ℕ) (h : ℕ) :=
  let t := min h (limit n)
  finish w t (dense (guardField n F) n w false t)
variable {m : Mem n}
theorem lookupSound (h : Accurate (guardField n F) w d false m) (s : Ix n)
    (z : Result n) (e : lookupDesign w d m s = some z) : Valid F w d (design z) := by
  simp only [lookupDesign] at e
  cases t : read m (pin s) with
  | none => simp [t,attach] at e
  | some a =>
    obtain ⟨p,_,_,j,u⟩ := h.1 _ _ _ _ t
    rw [initEdge,topHit] at u
    rw [t] at e
    cases b : read (dense (onMiss n (some a)) n w true d) (baseKey n) with
    | none => simp [b,attach] at e
    | some v =>
      rw [b,attach] at e
      cases e
      obtain ⟨q,_,l,_,r⟩ := (denseExact (onMiss n (some a)) w n d true).1 _ _ _ _ b
      have zc := sizeEq (inBank q)
      rw [l,sizeEq (n:=n) (empty_subset _),card_empty] at zc
      have v0 : (unpack v).mask=∅ := card_eq_zero.mp zc.symm
      rw [initEdge,v0,show onMiss n (some a) = negative n (decode n a.bits) from noFieldEq ..,
        topMiss] at r
      exact ⟨inBank p,j,u,r⟩
theorem atRoot (h : Accurate (guardField n F) w d false m)
    (p : P ⊆ range n) (u : robust F n d P) :
    ∃ z, finish w d m = some z ∧ resultCost z ≤ price w P := by
  obtain ⟨a,t,j⟩ := h.2 _ (initial n false) _ (by simp) (topFits p) (startAllowed p) (by rw [initEdge,topHit]; exact u.1)
  obtain ⟨q,_,l,_,_⟩ := h.1 _ _ _ _ t
  have eq : (unpack a).mask.card=P.card := by rw [←sizeEq (inBank q),l,sizeEq p]
  have r : Axis d (misses n (unpack a).mask) := by
    rw [compress (inBank q),eq,←compress p]
    exact u.2
  have ok : Axis d (region (onMiss n (some a)) (whole n) (zeroEdge n) ∅) := by
    rw [show onMiss n (some a) = negative n (decode n a.bits) from noFieldEq ..,topMiss]
    exact r
  obtain ⟨v,k,_⟩ := (denseExact _ w n d true).2 (whole n) (initial n true) ∅ (by simp) (topFits (empty_subset _)) (by simp [allowed]) (by rw [initEdge]; exact ok)
  have f : lookupDesign w d m (count n P) = some ⟨a,v.tree⟩ := by
    simp only [lookupDesign,pin,baseKey,t,k,attach]
  obtain ⟨b,x,y⟩ := scanBest resultCost (f:=fun s => ⟨lookupDesign w d m s,0⟩)
    (a:=⟨a,v.tree⟩) ⟨_,List.mem_finRange _,f⟩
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
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
