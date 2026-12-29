import SmallRAM
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
variable {m : Marks n} {k : Ix n} {mini : Bool}
abbrev Scope (n : ℕ) := Rect n × Marks n
def initial (n : ℕ) (mini : Bool) : Marks n :=
  ((!mini,clip n 0),(!mini,clip n 0))
theorem initEdge (n : ℕ) (mini : Bool) : edge (initial n mini) = zeroEdge n := by
  cases mini <;> rfl
theorem startAllowed (p : P ⊆ range n) : allowed (initial n false) P := by
  intro i g
  have u := mem_range.mp (p g)
  simp [initial,bound,clip]; omega
def flags (n : ℕ) := [false,true] ×ˢ digits n
def scopes (n : ℕ) (mini : Bool) : List (Scope n) :=
  (pairs n ×ˢ pairs n) ×ˢ (if mini then [initial n true] else flags n ×ˢ flags n)
theorem flagListed (a : Flag n) : a ∈ flags n := by
  rcases a with ⟨_|_,k⟩ <;> simp [flags,digits,List.mem_finRange]
theorem listed (h : mini=true → m=initial n true) : (R,m) ∈ scopes n mini := by
  rcases R with ⟨⟨i,j⟩,k,l⟩
  have t (u : Ix n) : u ∈ digits n := List.mem_finRange _
  cases mini
  · exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨List.mem_product.mpr ⟨t _,t _⟩,
      List.mem_product.mpr ⟨t _,t _⟩⟩,List.mem_product.mpr ⟨flagListed _,flagListed _⟩⟩
  simp [scopes,pairs,t,List.mem_product,h rfl]
def count (n : ℕ) (P : Mask) := clip n P.card
def Safe (F : Field) (w : ℕ → ℕ) (d : ℕ) (R : Rect n) (m : Marks n) (k : Ix n)
    (e : Entry n) : Prop :=
  fits R e.mask ∧ allowed m e.mask ∧ count n e.mask = k ∧ e.cost = price w e.mask ∧
  Correct d (region F R (edge m) e.mask) e.tree
def Accurate (F : Field) (w : ℕ → ℕ) (d : ℕ) (mini : Bool) (T : Mem n) : Prop :=
  (∀ R m k z, read T (R,m,k) = some z → Safe F w d R m k (unpack z)) ∧
  (∀ R m P, (mini=true → m=initial n true ∧ P=∅) → fits R P → allowed m P →
    Axis d (region F R (edge m) P) →
    ∃ z, read T (R,m,count n P) = some z ∧ z.cost ≤ price w P)

abbrev Seed (n : ℕ) := Scope n × Bool × Pair n
def seeds (n : ℕ) (mini : Bool) : List (Seed n) :=
  scopes n mini ×ˢ [false,true] ×ˢ pairs n
def token (i : Seed n) : Sig n :=
  (if i.2.1 then i.1.1.1.1 else clip n n, i.2.2)
def oldSeed (i : Seed n) : Fast.Seed n := ((i.1.1,edge i.1.2),token i)
def seedKey (i : Seed n) : Key n :=
  (i.1.1,i.1.2,count n (little (token i).1))
def seed (F : Field) (w : ℕ → ℕ) (i : Seed n) : Bid n :=
  (seedKey i, if allowed i.1.2 (little (token i).1) then (Fast.seed F w (oldSeed i)).2 else none)
def initSmall (F : Field) (n : ℕ) (w : ℕ → ℕ) (mini : Bool) :=
  fill (seed F w) (seeds n mini)

theorem corner (p : fits R P) (a : Axis 0 (region F R (edge m) P)) :
    ∃ b : Bool, little (if b then R.1.1 else clip n n) = P := by
  cases a with
  | leaf u =>
    by_cases z : P.Nonempty
    · obtain ⟨i,r⟩ := z
      have t := p i r
      have v : region F R (edge m) P i (n-1-i) :=
        ⟨t.2,Or.inr (Or.inr (Or.inr ⟨i,r,le_rfl,by omega⟩))⟩
      have h : region F R (edge m) P R.1.1.val (n-1-i) := by
        have j := t.2.1
        exact ⟨⟨le_rfl,j.trans_lt t.2.2.1,t.2.2.2⟩,Or.inr (Or.inr (Or.inr ⟨i,r,j,by omega⟩))⟩
      have eq := (u _ _ _ _ h v).1
      refine ⟨true,?_⟩
      have one := card_le_one.mp (oneContact F _ p u)
      simp only [little,if_true,eq,if_pos t.1]
      ext j
      exact ⟨fun g => (mem_singleton.mp g).symm ▸ r,fun g => mem_singleton.mpr (one j g i r)⟩
    refine ⟨false,?_⟩
    simp [little,clip,not_nonempty_iff_eq_empty.mp z]
theorem baseSmall (F : Field) (w : ℕ → ℕ) (n : ℕ) (mini : Bool) :
    Accurate F w 0 mini (initSmall F n w mini) := by
  constructor
  · intro R m k z h
    obtain ⟨i,_,r⟩ := filled h
    simp only [seed,seedKey,Fast.seed,oldSeed,Prod.mk.injEq] at r
    obtain ⟨⟨rfl,rfl,rfl⟩,v⟩ := r
    split at v
    · rename_i y
      split at v
      · rename_i x
        cases v
        rw [seedEq]
        refine ⟨x.1,y,rfl,rfl,le_refl _,?_⟩
        intro a b e
        have j := bounded e
        exact x.2.2 a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) e
      contradiction
    contradiction
  intro R m P g p y a
  obtain ⟨b,t⟩ := corner p a
  cases a with
  | leaf u =>
    have label : ∃ z : Pair n, ∀ x y, region F R (edge m) P x y → (z.1.val,z.2.val)=(x,y) := by
      by_cases pos : ∃ x y, region F R (edge m) P x y
      · obtain ⟨x,y,v⟩ := pos
        have := bounded v
        exact ⟨(⟨x,by omega⟩,⟨y,by omega⟩),fun a b j => Prod.ext (u _ _ _ _ v j).1 (u _ _ _ _ v j).2⟩
      exact ⟨zeroEdge n,fun x y v => False.elim (pos ⟨x,y,v⟩)⟩
    obtain ⟨s,z⟩ := label
    let i : Seed n := ((R,m),b,s)
    have x : little (token i).1 = P := t
    have key : leafTest F (Fast.seedKey (oldSeed i)) (little (token i).1) (token i) := by
      simp only [Fast.seedKey,oldSeed,x,leafTest]
      exact ⟨p,trivial,fun a _ b _ e => z a b e⟩
    have offer : Offered (seed F w) (seeds n mini) (R,m,count n P) (seedVal w (token i)) := by
      refine ⟨i,List.mem_product.mpr ⟨listed (fun e => (g e).1),List.mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
      · cases b <;> simp
      · exact (List.mem_product.mp (allSigns (token i))).2
      have j : allowed i.1.2 (little (token i).1) := by rw [x];exact y
      have k : seedKey i = (R,m,count n P) := by rw [seedKey,x]
      rw [seed,k,if_pos j,Fast.seed]
      change (_,if leafTest F (Fast.seedKey (oldSeed i)) (little (token i).1) (token i)
        then some (seedVal w (token i)) else none) = _
      rw [if_pos key]
    obtain ⟨z,bv,cost⟩ := fillBest offer
    have j : (seedVal w (token i)).cost = price w (little (token i).1) := congrArg Entry.cost (seedEq w (token i))
    rw [j,x] at cost
    exact ⟨z,bv,cost⟩
#print axioms baseSmall
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
