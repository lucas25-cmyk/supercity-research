import Diagonal
import Engine
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

def digits (n : ℕ) := List.finRange (n+2)
def pairs (n : ℕ) : List (Pair n) := digits n ×ˢ digits n
def signs (n : ℕ) : List (Sig n) := digits n ×ˢ pairs n
def cells (n : ℕ) : List (Cell n) := (pairs n ×ˢ pairs n) ×ˢ pairs n ×ˢ signs n
def steps (n : ℕ) : List (Cut n × Sig n × Sig n) :=
  ([false,true] ×ˢ digits n) ×ˢ signs n ×ˢ signs n
theorem allSigns (s : Sig n) : s ∈ signs n := by
  rcases s with ⟨i,j,k⟩
  simp [signs,pairs,digits,List.mem_product,List.mem_finRange]
theorem allCells (a : Cell n) : a ∈ cells n := by
  rcases a with ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,s⟩
  simp [cells,allSigns,pairs,digits,List.mem_product,List.mem_finRange]
theorem allSteps (c : Cut n) (a b : Sig n) : (c,a,b) ∈ steps n := by
  rcases c with ⟨_|_,k⟩ <;> simp [steps,allSigns,digits,List.mem_product,List.mem_finRange]
inductive Tree (n : ℕ) where
  | done (z : Pair n)
  | fork (c : Cut n) (L H : Tree n)
def reply : Tree n → ℕ → ℕ → ℕ × ℕ
  | .done z, _, _ => (z.1.val,z.2.val)
  | .fork c L H, x, y =>
    if valAt c.1 x y < c.2.val then reply L x y else reply H x y
def height : Tree n → ℕ
  | .done _ => 0
  | .fork _ L H => (max (height L) (height H))+1
def Correct (d : ℕ) (A : Region) (t : Tree n) : Prop :=
  height t ≤ d ∧ ∀ x y, A x y → reply t x y = (x,y)
theorem correctAxis {A : Region} {t : Tree n} (h : Correct d A t) : Axis d A := by
  induction t generalizing A d with
  | done z =>
    apply Axis.leaf
    intro x y a b e g
    exact Prod.mk.inj ((h.2 x y e).symm.trans (h.2 a b g))
  | fork c L H il ih =>
    obtain ⟨m,k⟩ := h
    simp only [height] at m
    cases d with
    | zero => omega
    | succ d =>
      have le : Axis d (below A c) := by
        apply il
        refine ⟨by omega,?_⟩
        intro x y e
        simpa only [reply,if_pos e.2] using k x y e.1
      have ge : Axis d (above A c) := by
        apply ih
        refine ⟨by omega,?_⟩
        intro x y e
        simpa only [reply,if_neg (not_lt_of_ge e.2)] using k x y e.1
      rcases c with ⟨_|_,t⟩
      · exact Axis.col t.val le ge
      exact Axis.row t.val le ge
theorem joinCorrect {A : Region} {c : Cut n} {l r : Tree n}
    (h : Correct d (below A c) l) (g : Correct d (above A c) r) :
    Correct (d+1) A (.fork c l r) := by
  refine ⟨Nat.succ_le_succ (max_le h.1 g.1),?_⟩
  intro x y u
  rw [reply]
  split
  · exact h.2 x y ⟨u,by assumption⟩
  exact g.2 x y ⟨u,by omega⟩
theorem branch {A : Region} (bd : ∀ x y, A x y → x ≤ n ∧ y ≤ n)
    (h : Axis (d+1) A) : ∃ c : Cut n, Axis d (below A c) ∧ Axis d (above A c) := by
  cases h with
  | leaf u =>
    exact ⟨(true,clip n 0),.leaf (fun _ _ _ _ x y => u _ _ _ _ x.1 y.1),
      .leaf (fun _ _ _ _ x y => u _ _ _ _ x.1 y.1)⟩
  | row k l r =>
    refine ⟨(true,clip n k),restrictAxis l ?_,restrictAxis r ?_⟩ <;>
      intro x y a <;> have := bd x y a.1 <;> refine ⟨a.1,?_⟩ <;>
      simp [below,above,clip,valAt] at a <;> omega
  | col k l r =>
    refine ⟨(false,clip n k),restrictAxis l ?_,restrictAxis r ?_⟩ <;>
      intro x y a <;> have := bd x y a.1 <;> refine ⟨a.1,?_⟩ <;>
      simp [below,above,clip,valAt] at a <;> omega
theorem bounded {x y : ℕ} (u : region F R E P x y) : x ≤ n ∧ y ≤ n := by
  have a := u.1
  unfold inside at a
  omega
structure Entry (n : ℕ) where
  mask : Mask
  tree : Tree n
  cost : ℕ
abbrev Book (n : ℕ) := Table (Cell n) (Entry n)
def OK (F : Field) (w : ℕ → ℕ) (d : ℕ) (R : Rect n) (E : Pair n) (s : Sig n)
    (z : Entry n) : Prop :=
  fits R z.mask ∧ sig n z.mask = s ∧ z.cost = price w z.mask ∧
  Correct d (region F R E z.mask) z.tree
def ExactTable (F : Field) (w : ℕ → ℕ) (d : ℕ) (T : Book n) : Prop :=
  (∀ R E s z, (fetch (R,E,s) T).out = some z → OK F w d R E s z) ∧
  (∀ R E P, fits R P → Axis d (region F R E P) →
     ∃ z, (fetch (R,E,sig n P) T).out = some z ∧ z.cost ≤ price w P)
instance (n : ℕ) (P : Mask) (x y : ℕ) : Decidable (hits n P x y) := by
  unfold hits; infer_instance
instance (F : Field) (R : Rect n) (E : Pair n) (P : Mask) (x y : ℕ) :
    Decidable (region F R E P x y) := by unfold region; infer_instance
instance (R : Rect n) (P : Mask) : Decidable (fits R P) := by unfold fits; infer_instance
-- There are only n+1 possible masks at depth zero.
def little (i : Ix n) : Mask := if i.val < n then {i.val} else ∅
def leafTest (F : Field) (a : Cell n) (M : Mask) (g : Sig n) : Prop :=
  fits a.1 M ∧ sig n M = a.2.2 ∧ ∀ x ∈ range (n+1), ∀ y ∈ range (n+1), region F a.1 a.2.1 M x y →
    (g.2.1.val,g.2.2.val) = (x,y)
instance (F : Field) (a : Cell n) (M : Mask) (g : Sig n) : Decidable (leafTest F a M g) := by
  unfold leafTest; apply instDecidableAnd
def checkLeaf (F : Field) (w : ℕ → ℕ) (a : Cell n) (g : Sig n) : Option (Entry n) :=
  let M := little g.1
  if leafTest F a M g then
    some ⟨M,.done g.2,price w M⟩
  else none
def points (n : ℕ) := List.range (n+1) ×ˢ List.range (n+1)
def bad (F : Field) (a : Cell n) (g : Sig n) (p : ℕ × ℕ) : Run (Option Unit) :=
  let ok := region F a.1 a.2.1 (little g.1) p.1 p.2 → (g.2.1.val,g.2.2.val) = p
  letI : Decidable ok := by unfold ok; infer_instance
  ⟨if ok then none else some (), 4*n+40⟩
def examine (F : Field) (a : Cell n) (g : Sig n) :=
  scan (fun _ => 0) (bad F a g) (points n)
theorem examined (F : Field) (a : Cell n) (g : Sig n) :
    (examine F a g).out = none ↔
    ∀ x ∈ range (n+1), ∀ y ∈ range (n+1), region F a.1 a.2.1 (little g.1) x y →
       (g.2.1.val,g.2.2.val) = (x,y) := by
  constructor
  · intro t x u y v k
    by_contra e
    have z : Builds (bad F a g) (points n) () := by
      refine ⟨(x,y),List.mem_product.mpr ⟨List.mem_range.mpr (mem_range.mp u),
        List.mem_range.mpr (mem_range.mp v)⟩,?_⟩
      simp only [bad,if_neg (show ¬ (region F a.1 a.2.1 (little g.1) x y →
          (g.2.1.val,g.2.2.val) = (x,y)) from fun h => e (h k))]
    obtain ⟨_,j,_⟩ := scanBest (fun _ => 0) z
    cases t.symm.trans j
  intro t
  cases e : (examine F a g).out with
  | none => rfl
  | some a' =>
    obtain ⟨⟨x,y⟩,m,k⟩ := scanSound (show (scan _ (bad F a g) (points n)).out = some a' from e)
    obtain ⟨u,v⟩ := List.mem_product.mp m
    have j := t x (mem_range.mpr (List.mem_range.mp u)) y (mem_range.mpr (List.mem_range.mp v))
    simp only [bad,if_pos j] at k
    contradiction
def start (F : Field) (w : ℕ → ℕ) (a : Cell n) (g : Sig n) : Run (Option (Entry n)) :=
  let q := examine F a g
  let M := little g.1
  ⟨if fits a.1 M ∧ sig n M = a.2.2 ∧ q.out = none
   then some ⟨M,.done g.2,price w M⟩ else none, q.work+30⟩
theorem start_eq (F : Field) (w : ℕ → ℕ) (a : Cell n) (g : Sig n) :
    (start F w a g).out = checkLeaf F w a g := by
  simp only [start,checkLeaf,leafTest,examined]
def startBound (n : ℕ) := (n+1)*(n+1)*(4*n+40+6)+1+30
theorem start_work (F : Field) (w : ℕ → ℕ) (a : Cell n) (g : Sig n) :
    (start F w a g).work ≤ startBound n := by
  have u := scanWork (fun _ => 0) (bad F a g) (points n) (4*n+40) (fun i => le_rfl)
  rw [show (points n).length = (n+1)*(n+1) by simp [points,List.length_product]] at u
  exact Nat.add_le_add_right u 30
def init (n : ℕ) (F : Field) (w : ℕ → ℕ) : Run (Book n) :=
  tab (fun a => scan Entry.cost (start F w a) (signs n)) (cells n)
theorem seedSound (g : Sig n) (z : Entry n) (e : checkLeaf F w (R,E,s) g = some z) :
    OK F w 0 R E s z := by
  unfold checkLeaf at e
  dsimp only at e
  split at e
  · rename_i f
    cases e
    refine ⟨f.1,f.2.1,rfl,le_refl _,?_⟩
    intro x y u
    have v := bounded u
    exact f.2.2 x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega)) u
  contradiction
theorem seedBuilt (w : ℕ → ℕ) (h : fits R P) (a : Axis 0 (region F R E P)) :
    ∃ g : Sig n, ∃ z, checkLeaf F w (R,E,sig n P) g = some z ∧ z.cost ≤ price w P := by
  cases a with
  | leaf u =>
    have e : ∃ i : Ix n, little i = P := by
      by_cases pos : P.Nonempty
      · obtain ⟨i,v⟩ := pos
        have t := (h i v).1
        have c := card_le_one.mp (oneContact F E h u)
        refine ⟨⟨i,by omega⟩,?_⟩
        simp only [little,if_pos t]
        ext j
        exact ⟨fun g => (mem_singleton.mp g).symm ▸ v,fun g => mem_singleton.mpr (c j g i v)⟩
      refine ⟨⟨n,by omega⟩,?_⟩
      simp [little,not_nonempty_iff_eq_empty.mp pos]
    obtain ⟨i,hi⟩ := e
    have e : ∃ z : Pair n, ∀ x y, region F R E P x y → (z.1.val,z.2.val) = (x,y) := by
      by_cases pos : ∃ x y, region F R E P x y
      · obtain ⟨x,y,k⟩ := pos
        have := bounded k
        refine ⟨(⟨x,by omega⟩,⟨y,by omega⟩),?_⟩
        intro a b t
        exact Prod.ext (u x y a b k t).1 (u x y a b k t).2
      exact ⟨(clip n 0,clip n 0),fun x y k => False.elim (pos ⟨x,y,k⟩)⟩
    obtain ⟨z,hz⟩ := e
    refine ⟨(i,z),⟨P,.done z,price w P⟩,?_,le_rfl⟩
    have check : leafTest F (R,E,sig n P) P (i,z) := ⟨h,rfl,fun x _ y _ => hz x y⟩
    simp only [checkLeaf,hi,if_pos check]
theorem baseExact (n : ℕ) (F : Field) (w : ℕ → ℕ) :
    ExactTable F w 0 (init n F w).out := by
  constructor
  · intro R E s z h
    rw [init,fetchTab _ (allCells _)] at h
    obtain ⟨g,_,k⟩ := scanSound h
    exact seedSound g z ((start_eq ..).symm.trans k)
  intro R E P p a
  obtain ⟨g,z,f,q⟩ := seedBuilt w p a
  rw [init,fetchTab _ (allCells _)]
  obtain ⟨v,i,k⟩ := scanBest Entry.cost (f:=start F w (R,E,sig n P))
    (a:=z) ⟨g,allSigns g,(start_eq ..).trans f⟩
  exact ⟨v,i,k.trans q⟩
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
