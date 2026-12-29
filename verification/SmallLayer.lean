import SmallBase
import BridgeFlags
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
variable {m : Marks n} {k t : Ix n} {mini : Bool} {T : Mem n}
abbrev Move (n : ℕ) := Scope n × Cut n × Sig n
def trials (n : ℕ) (mini : Bool) := if mini then [Z n] else signs n
def moves (n : ℕ) (mini : Bool) : List (Move n) :=
  scopes n mini ×ˢ flags n ×ˢ trials n mini
def loKey (i : Move n) : Key n := (low i.1.1 i.2.1,lo i.1.2 i.2.1 i.2.2.1,i.2.2.2.1)
def hiKey (i : Move n) : Key n := (high i.1.1 i.2.1,hi i.1.2 i.2.1 i.2.2.1,i.2.2.2.2)
def dest (i : Move n) : Key n :=
  (i.1.1,i.1.2,clip n (i.2.2.2.1.val+i.2.2.2.2.val))
def scatter (T : Mem n) (i : Move n) : Bid n :=
  (dest i,meld i.2.1 (read T (loKey i)) (read T (hiKey i)))
def grow (mini : Bool) (T : Mem n) := fill (scatter T) (moves n mini)
def dense (F : Field) (n : ℕ) (w : ℕ → ℕ) (mini : Bool) : ℕ → Mem n
  | 0 => initSmall F n w mini
  | d+1 => grow mini (dense F n w mini d)

theorem sizeEq (h : P ⊆ range n) : (count n P).val=P.card := sigCard h
theorem addKey (p : fits (low R c) P) (q : fits (high R c) Q) :
    clip n ((count n P).val + (count n Q).val)=count n (P∪Q) := by
  rw [sizeEq (inBank p),sizeEq (inBank q)]
  simp only [count,card_union_of_disjoint (mergeFits p q).2]
theorem mergeSafe {L H : Entry n} {a b : Ix n}
    (l : Safe F w d (low R c) (lo m c t) a L)
    (r : Safe F w d (high R c) (hi m c t) b H) :
    Safe F w (d+1) R m (clip n (a.val+b.val)) (couple c L H) := by
  obtain ⟨p,u,rfl,l1,l2⟩ := l
  obtain ⟨q,v,rfl,r1,r2⟩ := r
  have g := mergeFits p q
  refine ⟨g.1,?_,(addKey p q).symm,?_,joinCorrect (c:=c) ?_ ?_⟩
  · intro i z
    exact (mem_union.mp z).elim ((partLow p).mp u i) (backHigh v i)
  · simp only [couple,l1,r1,price,sum_union g.2]
  · simp only [couple,lowImage F (edge m) L.mask q]
    exact ⟨l2.1,fun x y a => l2.2 x y ((leftBridge q v).1 x y a)⟩
  simp only [couple,highImage F (edge m) H.mask p]
  rw [rightBridge] at r2
  exact r2

theorem sound (h : Accurate F w d mini T) (i : Move n) (z : Record n)
    (e : scatter T i = ((R,m,k),some z)) : Safe F w (d+1) R m k (unpack z) := by
  rcases i with ⟨⟨R',m'⟩,c,t,a,b⟩
  simp only [scatter,dest,loKey,hiKey,Prod.mk.injEq] at e
  obtain ⟨⟨rfl,rfl,rfl⟩,e⟩ := e
  cases l : read T (low R' c,lo m' c t,a) with
  | none => simp [l,meld] at e
  | some L =>
    cases r : read T (high R' c,hi m' c t,b) with
    | none => simp [l,r,meld] at e
    | some H =>
      simp [l,r,meld] at e
      subst z
      rw [projection]
      exact mergeSafe (h.1 _ _ _ _ l) (h.1 _ _ _ _ r)

theorem neutral (c : Cut n) (t : Ix n) :
    lo (initial n true) c t = initial n true ∧ hi (initial n true) c t = initial n true := by
  have e (k : Ix n) : bypass (initial n true).1 (initial n true).2 k := by
    unfold bypass
    exact le_or_gt k.val (clip n 0).val
  rcases c with ⟨_|_,k⟩
  · have e' : bypass (initial n true).2 (initial n true).1 k := e k
    simp [lo,hi,light,heavy,e']
  simp [lo,hi,light,heavy,e]
theorem growExact (h : Accurate F w d mini T) : Accurate F w (d+1) mini (grow mini T) := by
  constructor
  · intro R m k z e
    obtain ⟨i,_,t⟩ := filled e
    exact sound h i z t
  intro R m P b p j a
  obtain ⟨c,l,r⟩ := branch (n:=n) (fun _ _ => bounded) a
  obtain ⟨U,V,u,v,rfl⟩ := splitMask c p
  have z (g : mini=true) : m=initial n true ∧ U=∅ ∧ V=∅ :=
    ⟨(b g).1,Finset.union_eq_empty.mp (b g).2⟩
  rw [lowImage F _ U v] at l
  rw [highImage F _ V u] at r
  have jl : allowed (lo m c (pass c V)) U :=
    (partLow u).mpr (fun i e => j i (mem_union_left _ e))
  have jr : allowed (hi m c (pass c V)) V :=
    partHigh v (fun i e => j i (mem_union_right _ e))
  obtain ⟨L,f,x⟩ := h.2 _ _ _ (fun g => ⟨by rw [(z g).1];exact (neutral ..).1,(z g).2.1⟩)
    u jl (restrictAxis l ((leftBridge v jr).2 rfl))
  obtain ⟨H,k,y⟩ := h.2 _ _ _ (fun g => ⟨by rw [(z g).1];exact (neutral ..).2,(z g).2.2⟩)
    v jr (by rw [rightBridge];exact r)
  have offer : Offered (scatter T) (moves n mini) (R,m,count n (U∪V)) (fuse c L H) := by
    refine ⟨((R,m),c,pass c V,count n U,count n V),List.mem_product.mpr
      ⟨listed (fun g => (b g).1),List.mem_product.mpr ⟨flagListed c,?_⟩⟩,?_⟩
    · cases mini
      · exact allSigns _
      rw [(z rfl).2.1,(z rfl).2.2]
      rcases c with ⟨_|_,j⟩ <;> simp [trials,pass,Z,sig,count]
    simp [scatter,loKey,hiKey,dest,addKey u v,f,k,meld]
  obtain ⟨t,ht,g⟩ := fillBest offer
  refine ⟨t,ht,g.trans ?_⟩
  unfold price
  rw [sum_union (mergeFits u v).2]
  exact Nat.add_le_add x y
theorem denseExact (F : Field) (w : ℕ → ℕ) (n d : ℕ) (mini : Bool) :
    Accurate F w d mini (dense F n w mini d) := by
  induction d with
  | zero => exact baseSmall ..
  | succ d ih => exact growExact ih
#print axioms mergeSafe
#print axioms denseExact
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
