import RAM
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

abbrev Scope (n : ℕ) := Rect n × Pair n
abbrev Seed (n : ℕ) := Scope n × Sig n
abbrev Combine (n : ℕ) := Scope n × Cut n × Sig n × Sig n
def Z (n : ℕ) : Sig n := sig n ∅
def scopes (n : ℕ) (mini : Bool) : List (Scope n) :=
  (pairs n ×ˢ pairs n) ×ˢ (if mini then [zeroEdge n] else pairs n)
def seeds (n : ℕ) (mini : Bool) : List (Seed n) := scopes n mini ×ˢ signs n
def sigs (n : ℕ) (mini : Bool) : List (Sig n) := if mini then [Z n] else signs n
def moves (n : ℕ) (mini : Bool) : List (Combine n) :=
  scopes n mini ×ˢ ([false,true] ×ˢ digits n) ×ˢ sigs n mini ×ˢ sigs n mini
def seedVal (w : ℕ → ℕ) (g : Sig n) : Record n :=
  ⟨atom g.1,.done g.2,if g.1.val<n then w g.1.val else 0⟩
def seedKey (i : Seed n) : Cell n := (i.1.1,i.1.2,sig n (little i.2.1))
def seed (F : Field) (w : ℕ → ℕ) (i : Seed n) : Bid n :=
  (seedKey i, if leafTest F (seedKey i) (little i.2.1) i.2 then some (seedVal w i.2) else none)
def initFast (F : Field) (n : ℕ) (w : ℕ → ℕ) (mini : Bool) :=
  fill (seed F w) (seeds n mini)
def loKey (i : Combine n) : Cell n :=
  (low i.1.1 i.2.1,extend i.1.2 i.2.1 i.2.2.2,i.2.2.1)
def hiKey (i : Combine n) : Cell n := (high i.1.1 i.2.1,i.1.2,i.2.2.2)
def dest (i : Combine n) : Cell n := (i.1.1,i.1.2,joinSig i.2.2.1 i.2.2.2)
def meld (c : Cut n) (l h : Option (Record n)) : Option (Record n) :=
  l.bind fun a => h.map (fuse c a)
def scatter (m : Mem n) (i : Combine n) : Bid n :=
  (dest i, meld i.2.1 (read m (loKey i)) (read m (hiKey i)))
def grow (mini : Bool) (m : Mem n) := fill (scatter m) (moves n mini)
def dense (F : Field) (n : ℕ) (w : ℕ → ℕ) (mini : Bool) : ℕ → Mem n
  | 0 => initFast F n w mini
  | d+1 => grow mini (dense F n w mini d)
-- In the miss build only the empty contact signature is needed.
def Accurate (F : Field) (w : ℕ → ℕ) (d : ℕ) (mini : Bool) (m : Mem n) : Prop :=
  (∀ R E s z, read m (R,E,s) = some z → OK F w d R E s (unpack z)) ∧
  (∀ R E P, (mini = true → E = zeroEdge n ∧ P = ∅) → fits R P →
    Axis d (region F R E P) → ∃ z, read m (R,E,sig n P) = some z ∧ z.cost ≤ price w P)
variable {mini : Bool} {m : Mem n}
theorem listed (b : mini = true → E = zeroEdge n) : (R,E) ∈ scopes n mini := by
  rcases R with ⟨⟨i,j⟩,k,l⟩
  rcases E with ⟨u,v⟩
  cases mini
  · simp [scopes,pairs,digits,List.mem_product,List.mem_finRange]
  simp [scopes,pairs,digits,List.mem_product,List.mem_finRange,b rfl]
theorem seedEq (w : ℕ → ℕ) (g : Sig n) :
    unpack (seedVal w g) = ⟨little g.1,.done g.2,price w (little g.1)⟩ := by
  simp only [unpack,seedVal,atomWord]
  unfold little price
  split <;> simp
theorem seedOffered (i : Seed n) (z : Record n) (h : seed F w i = ((R,E,s),some z)) :
    OK F w 0 R E s (unpack z) := by
  rcases i with ⟨⟨R',E'⟩,g⟩
  simp only [seed,seedKey,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl,rfl⟩,t⟩ := h
  split at t
  · rename_i u
    cases t
    apply seedSound g
    simp only [checkLeaf,if_pos u,seedEq]
  contradiction
theorem baseFast (F : Field) (w : ℕ → ℕ) (n : ℕ) (mini : Bool) :
    Accurate F w 0 mini (initFast F n w mini) := by
  constructor
  · intro R E s z h
    obtain ⟨i,_,t⟩ := filled h
    exact seedOffered i z t
  intro R E P b p a
  obtain ⟨g,z,e,u⟩ := seedBuilt w p a
  simp only [checkLeaf] at e
  split at e
  · rename_i test
    cases e
    have eq : sig n (little g.1) = sig n P := test.2.1
    have j : Offered (seed F w) (seeds n mini) (R,E,sig n P) (seedVal w g) := by
      refine ⟨((R,E),g),List.mem_product.mpr ⟨listed (fun x => (b x).1),allSigns g⟩,?_⟩
      simp only [seed,seedKey,eq,if_pos test]
    obtain ⟨v,f,k⟩ := fillBest j
    have r : (seedVal w g).cost = price w (little g.1) := congrArg Entry.cost (seedEq w g)
    rw [r] at k
    exact ⟨v,f,k.trans u⟩
  contradiction
theorem moveSound (h : Accurate F w d mini m) (i : Combine n) (z : Record n)
    (e : scatter m i = ((R,E,s),some z)) : OK F w (d+1) R E s (unpack z) := by
  rcases i with ⟨⟨R',E'⟩,c,a,b⟩
  simp only [scatter,dest,loKey,hiKey,Prod.mk.injEq] at e
  obtain ⟨⟨rfl,rfl,rfl⟩,e⟩ := e
  cases l : read m (low R' c,extend E' c b,a) with
  | none => simp [l,meld] at e
  | some L =>
    cases r : read m (high R' c,E',b) with
    | none => simp [l,r,meld] at e
    | some H =>
      have t := h.1 _ _ _ _ l
      have u := h.1 _ _ _ _ r
      simp [l,r,meld] at e
      subst z
      rw [projection]
      apply coupled t u
      rw [target t.1 u.1,t.2.1,u.2.1]
theorem zeroExt (n : ℕ) (c : Cut n) : extend (zeroEdge n) c (Z n) = zeroEdge n := by
  rcases c with ⟨_|_,k⟩ <;> simp [extend,zeroEdge,Z,sig]
theorem onList (h : mini = true → P = ∅) : sig n P ∈ sigs n mini := by
  cases mini
  · exact allSigns _
  simp [sigs,h rfl,Z]
theorem growExact (h : Accurate F w d mini m) : Accurate F w (d+1) mini (grow mini m) := by
  constructor
  · intro R E s z e
    obtain ⟨i,_,t⟩ := filled e
    exact moveSound h i z t
  intro R E P b p a
  obtain ⟨c,l,r⟩ := branch (n:=n) (fun _ _ => bounded) a
  obtain ⟨U,V,u,v,rfl⟩ := splitMask c p
  have z (g : mini=true) : E=zeroEdge n ∧ U=∅ ∧ V=∅ :=
    ⟨(b g).1,Finset.union_eq_empty.mp (b g).2⟩
  rw [lowImage F E U v] at l
  rw [highImage F E V u] at r
  obtain ⟨L,f,j⟩ := h.2 _ _ _ (fun g => ⟨by rw [(z g).1,(z g).2.2];exact zeroExt n c,(z g).2.1⟩) u l
  obtain ⟨H,k,o⟩ := h.2 _ _ _ (fun g => ⟨(z g).1,(z g).2.2⟩) v r
  have offer : Offered (scatter m) (moves n mini) (R,E,sig n (U∪V)) (fuse c L H) := by
    refine ⟨((R,E),c,sig n U,sig n V),List.mem_product.mpr ⟨listed (fun g => (b g).1),?_⟩,?_⟩
    · exact List.mem_product.mpr ⟨(List.mem_product.mp (allSteps c (Z n) (Z n))).1,
        List.mem_product.mpr ⟨onList (fun g => (z g).2.1),onList (fun g => (z g).2.2)⟩⟩
    simp [scatter,loKey,hiKey,dest,target u v,f,k,meld]
  obtain ⟨t,ht,g⟩ := fillBest offer
  refine ⟨t,ht,g.trans ?_⟩
  unfold price
  rw [sum_union (mergeFits u v).2]
  exact Nat.add_le_add j o
theorem denseExact (F : Field) (w : ℕ → ℕ) (n d : ℕ) (mini : Bool) :
    Accurate F w d mini (dense F n w mini d) := by
  induction d with
  | zero => exact baseFast ..
  | succ d ih => exact growExact ih
#print axioms denseExact
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
