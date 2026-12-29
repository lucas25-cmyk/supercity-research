import Pivot
namespace Audit.WindowPrice
open Finset
variable {α : Type} [DecidableEq α]

/-- A monotone test on allowed edges. The two children at a join
    must use disjoint edges in the witness. -/
inductive Gate (α : Type) where
  | zero
  | unit
  | edge (a : α)
  | either (l r : Gate α)
  | join (l r : Gate α)

namespace Gate
inductive Shows : Gate α → Finset α → Prop where
  | unit : Shows .unit ∅
  | edge (a : α) : Shows (.edge a) {a}
  | left {l r X} : Shows l X → Shows (.either l r) X
  | right {l r X} : Shows r X → Shows (.either l r) X
  | both {l r X Y} : Shows l X → Shows r Y → Disjoint X Y → Shows (.join l r) (X ∪ Y)

structure Score (α : Type) where
  price : ℕ
  forced : Finset α

def alt (b : ℕ) (l r : Score α) : Score α :=
  ⟨min l.price r.price,
    if l.price > b then r.forced else
    if r.price > b then l.forced else l.forced ∩ r.forced⟩

def read (G : Finset α) (b : ℕ) : Gate α → Score α
  | .zero => ⟨b+1,∅⟩
  | .unit => ⟨0,∅⟩
  | .edge a => ⟨if a ∈ G then 1 else b+1,{a}⟩
  | .either l r => alt b (read G b l) (read G b r)
  | .join l r => ⟨(read G b l).price + (read G b r).price,
       (read G b l).forced ∪ (read G b r).forced⟩

theorem sound {G X : Finset α} {b : ℕ} {g : Gate α}
    (h : Shows g X) (ok : X ⊆ G) (room : X.card ≤ b) :
    (read G b g).price ≤ X.card ∧ (read G b g).forced ⊆ X := by
  induction h with
  | unit => simp [read]
  | edge a => simp [read,ok (mem_singleton_self a)]
  | @left l r X _ ih =>
    obtain ⟨m,s⟩ := ih ok room
    have n := m.trans room
    simp only [read,alt,gt_iff_lt,not_lt.mpr n,if_false]
    refine ⟨(min_le_left ..).trans m,?_⟩
    split
    · exact s
    · exact inter_subset_left.trans s
  | @right l r X _ ih =>
    obtain ⟨m,s⟩ := ih ok room
    have n := m.trans room
    simp only [read,alt,gt_iff_lt,not_lt.mpr n,if_false]
    refine ⟨(min_le_right ..).trans m,?_⟩
    split
    · exact s
    · exact inter_subset_right.trans s
  | @both l r X Y _ _ d ih jh =>
    rw [card_union_of_disjoint d] at room ⊢
    obtain ⟨m,s⟩ := ih (subset_union_left.trans ok) (by omega)
    obtain ⟨n,t⟩ := jh (subset_union_right.trans ok) (by omega)
    exact ⟨Nat.add_le_add m n,union_subset_union s t⟩

theorem conflict {G H X Y : Finset α} {b c : ℕ} {g h : Gate α}
    (gl : Shows g X) (gr : Shows h Y) (x : X ⊆ G) (y : Y ⊆ H)
    (bx : X.card ≤ b) (by' : Y.card ≤ c) (apart : Disjoint X Y) :
    Disjoint (read G b g).forced (read H c h).forced :=
  apart.mono (sound gl x bx).2 (sound gr y by').2

/-- Outside costs can be propagated from a parent to either child.
    A join adds its sibling's inside lower bound. -/
theorem joinPass (a b ma mb rest cap : ℕ)
    (x : ma ≤ a) (y : mb ≤ b) (h : a+b+rest≤cap) :
    a+(rest+mb)≤cap ∧ b+(rest+ma)≤cap := by omega

theorem clip (a b c : ℕ) (ok : a ≤ b) : min a (c+1) ≤ b :=
  (min_le_left ..).trans ok
end Gate

#print axioms Gate.sound
#print axioms Gate.conflict
#print axioms Gate.joinPass
#print axioms Gate.clip
end Audit.WindowPrice
