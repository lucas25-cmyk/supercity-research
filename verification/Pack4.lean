import FourRows
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def ends4 (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}
def family (E : Edges) : Family4 := fun a => ∃ e ∈ E, a = ends4 e
def goodEnds (E : Edges) :=
  E.all fun e => decide (80 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 112)

theorem endsLegal {E : Edges} (good : goodEnds E) {a} (h : family E a) :
    a ⊆ Ico 80 112 ∧ a.card = 2 := by
  obtain ⟨⟨i,j⟩,m,rfl⟩ := h
  simp only [goodEnds,List.all_eq_true,decide_eq_true_eq] at good
  obtain ⟨u,v,w⟩ := good _ m
  change 80 ≤ i at u
  change i < j at v
  change j < 112 at w
  constructor
  · intro k hk
    simp [ends4] at hk
    rw [mem_Ico]
    omega
  · simp [ends4,ne_of_lt v]

def noTouch (b : ℕ × ℕ) (C : Edges) :=
  C.all fun c => decide (b.1 ≠ c.1 ∧ b.1 ≠ c.2 ∧ b.2 ≠ c.1 ∧ b.2 ≠ c.2)
def isolated (B C : Edges) := B.all (fun b => noTouch b C)
def distinctWords (B C : Edges) :=
  B.all fun b => C.all fun c => decide (ends4 b ≠ ends4 c)
def noBridge (B C D : Edges) :=
  B.all fun b => noTouch b C || noTouch b D

theorem noTouchSpec {b} {C : Edges} (t : noTouch b C) {c} (w : family C c) :
    Disjoint (ends4 b) c := by
  obtain ⟨e,h,rfl⟩ := w
  simp only [noTouch,List.all_eq_true,decide_eq_true_eq] at t
  have := t _ h
  simp only [ends4,disjoint_left,mem_insert,mem_singleton]
  grind

theorem isoSpec {B C : Edges} (ok : isolated B C) : Apart4 (family B) (family C) := by
  rintro _ ⟨b,h,rfl⟩ c v
  exact noTouchSpec (List.all_eq_true.mp ok _ h) v

theorem distinctSpec {B C : Edges} (ok : distinctWords B C) {b c}
    (v : family B b) (w : family C c) : b ≠ c := by
  obtain ⟨i,u,rfl⟩ := v
  obtain ⟨j,t,rfl⟩ := w
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok i u) j t)

theorem noBridgeSpec {B C D : Edges} (ok : noBridge B C D) {b c d}
    (v : family B b) (w : family C c) (x : family D d) : Disjoint b c ∨ Disjoint b d := by
  obtain ⟨i,u,rfl⟩ := v
  have k := List.all_eq_true.mp ok i u
  simp only [Bool.or_eq_true] at k
  rcases k with h|h
  · exact Or.inl (noTouchSpec h w)
  · exact Or.inr (noTouchSpec h x)

theorem legal0 : goodEnds edges0 := by decide +kernel
theorem legal1 : goodEnds edges1 := by decide +kernel
theorem legal2 : goodEnds edges2 := by decide +kernel
theorem legal3 : goodEnds edges3 := by decide +kernel

theorem unionSeven : Seven4 (family edges0) (family edges1) (family edges2) (family edges3) := by
  intro b v c w d x a u
  have i := noBridgeSpec (B:=edges0) (C:=edges1) (D:=edges2) (by decide +kernel) v w x
  have j := noBridgeSpec (B:=edges1) (C:=edges0) (D:=edges2) (by decide +kernel) w v x
  have k := noBridgeSpec (B:=edges2) (C:=edges0) (D:=edges1) (by decide +kernel) x v w
  have g : Local4 b c d := by
    refine ⟨distinctSpec (B:=edges0) (C:=edges1) (by decide +kernel) v w,
      distinctSpec (B:=edges0) (C:=edges2) (by decide +kernel) v x,
      distinctSpec (B:=edges1) (C:=edges2) (by decide +kernel) w x,?_⟩
    rw [disjoint_comm (a:=c) (b:=b)] at j
    rw [disjoint_comm (a:=d) (b:=b),disjoint_comm (a:=d) (b:=c)] at k
    tauto
  have r := (localEquiv (endsLegal legal0 v).2 (endsLegal legal1 w).2
    (endsLegal legal2 x).2).mpr g
  have sep : Disjoint (b ∪ c ∪ d) a := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨isoSpec (B:=edges0) (C:=edges3) (by decide +kernel) b v a u,
      isoSpec (B:=edges1) (C:=edges3) (by decide +kernel) c w a u⟩,
      isoSpec (B:=edges2) (C:=edges3) (by decide +kernel) d x a u⟩
  rw [card_union_of_disjoint sep,(endsLegal legal3 u).2]
  omega

#print axioms endsLegal
#print axioms unionSeven
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
