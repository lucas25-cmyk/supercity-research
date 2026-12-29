import Pack4
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2400000

def usable4 (E : Edges) (D : Finset ℕ) : Bool :=
  E.all fun e => decide (¬ ends4 e ⊆ D)

def select4 (D : Finset ℕ) : ℕ :=
  if usable4 edges0 D then 0 else
  if usable4 edges1 D then 1 else
  if usable4 edges2 D then 2 else 3

def row4 : ℕ → Edges
  | 0 => edges0
  | 1 => edges1
  | 2 => edges2
  | _ => edges3

theorem usableSpec {E : Edges} {D : Finset ℕ} : usable4 E D ↔ permit (family E) D := by
  simp only [usable4,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro h a ⟨e,v,rfl⟩
    exact h e v
  exact fun h e v => h _ ⟨e,v,rfl⟩

theorem selectOK (D : Finset ℕ) (small : D.card ≤ 6) :
    select4 D < 4 ∧ permit (family (row4 (select4 D))) D := by
  have fail (E) (h : ¬ usable4 E D) : ∃ a, family E a ∧ a ⊆ D := by
    by_contra no
    exact h (usableSpec.mpr fun a u v => no ⟨a,u,v⟩)
  unfold select4
  split
  · exact ⟨by decide,usableSpec.mp (by assumption : usable4 edges0 D)⟩
  split
  · exact ⟨by decide,usableSpec.mp (by assumption : usable4 edges1 D)⟩
  split
  · exact ⟨by decide,usableSpec.mp (by assumption : usable4 edges2 D)⟩
  rename_i x y z
  obtain ⟨a,u,s⟩ := fail _ x
  obtain ⟨b,v,t⟩ := fail _ y
  obtain ⟨c,w,r⟩ := fail _ z
  refine ⟨by decide,fun d l k => ?_⟩
  have lower := unionSeven a u b v c w d l
  have upper := card_le_card (union_subset (union_subset (union_subset s t) r) k)
  omega

theorem image4 {E : Edges} {C D : Finset ℕ} (bank : Ico 80 112 ⊆ C)
    (legal : goodEnds E) (p : permit (family E) D) {x y}
    (h : misses 112 (C \ D) x y) : checkedRegion (keeps4 E) 0 113 0 113 x y := by
  rcases h with ⟨rfl,rfl⟩|⟨xy,u,v⟩
  · simp [checkedRegion,keeps4]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  simp only [keeps4,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff]
  right
  refine ⟨xy,fun m => ?_⟩
  have bad : family E (ends4 (x,111-y)) := ⟨_,List.contains_iff_mem.mp m,rfl⟩
  have inC := (endsLegal legal bad).1.trans bank
  apply p _ bad
  intro i hi
  by_contra no
  have a := mem_sdiff.mpr ⟨inC hi,no⟩
  simp only [ends4,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact u a
  · exact v a

theorem encoderWorks (C : Finset ℕ) (r : Ico 80 112 ⊆ C) (s : C ⊆ install 1)
    (trees : ∀ i < 4, Axis 13 (checkedRegion (keeps4 (row4 i)) 0 113 0 113)) :
    ∀ w, ∀ F ∈ [hits,misses], Axis 13 (joint 112 (code 112 6 select4 w) (fun D => C \ D) F) := by
  intro w F hf
  have z : Axis 13 (hits 112 C) := by
    apply restrictAxis fullHit13
    rintro x y ⟨i,h,a⟩
    exact ⟨i,s h,a⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · apply restrictAxis z
    rintro x y ⟨D,_,i,h,a⟩
    exact ⟨i,(mem_sdiff.mp h).1,a⟩
  by_cases b : w < 4
  · have legal : goodEnds (row4 w) := by
      rcases (show w=0 ∨ w=1 ∨ w=2 ∨ w=3 by omega) with rfl|rfl|rfl|rfl
      · exact legal0
      · exact legal1
      · exact legal2
      · exact legal3
    apply restrictAxis (trees w b)
    rintro x y ⟨D,h,m⟩
    obtain ⟨a,rfl⟩ := mem_filter.mp h
    exact image4 r legal (selectOK D (memFault.mp a).2).2 m
  apply restrictAxis z
  rintro x y ⟨D,h,_⟩
  obtain ⟨a,rfl⟩ := mem_filter.mp h
  exact (b (selectOK D (memFault.mp a).2).1).elim

#print axioms selectOK
#print axioms image4
#print axioms encoderWorks
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
