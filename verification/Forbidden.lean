import Reports
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2400000

/-- The installed endpoints needed to realize the given label on a miss. -/
def needSet (n : ℕ) (C : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  if x+y<n then C ∩ {x,n-1-y} else ∅

theorem needSpec (n : ℕ) (C D : Finset ℕ) (x y : ℕ) :
    misses n (C \ D) x y ↔ worlds n x y ∧ needSet n C x y ⊆ D := by
  by_cases h : x+y<n
  · rw [needSet,if_pos h]
    have e : ¬(x=n ∧ y=n) := by omega
    simp only [misses,worlds,e,false_or,h,true_and,true_or,Finset.subset_iff,
      mem_inter,mem_insert,mem_singleton,mem_sdiff]
    grind
  · simp [misses,worlds,needSet,h]

def costCover (n f d m : ℕ) (C : Finset ℕ) : Prop :=
  ∃ msg : Finset ℕ → ℕ, (∀ D ∈ faults n f, msg D < m) ∧
   ∀ w < m, ∀ F ∈ [hits,misses], Axis d (joint n (code n f msg w) (fun D => C \ D) F)

def permit (bad : Finset ℕ → Prop) (D : Finset ℕ) : Prop :=
  ∀ T, bad T → ¬ T ⊆ D

def regionOf (n : ℕ) (C : Finset ℕ) (bad : Finset ℕ → Prop) : Region :=
  fun x y => worlds n x y ∧ permit bad (needSet n C x y)

def forbids (n f m : ℕ) (C : Finset ℕ) (B : ℕ → Finset ℕ → Prop) : Prop :=
  (∀ w < m, ∀ T, B w T → T ⊆ C ∧ T.card ≤ 2) ∧
    ∀ D ∈ faults n f, ∃ w < m, permit (B w) D

/-- Exact characterization, including arbitrary encoders and unused words.
An empty obstruction disables a word, a singleton forces a live contact. -/
theorem forbiddenCriterion {n f d m : ℕ} {C : Finset ℕ} (allHit : Axis d (hits n C)) :
    costCover n f d m C ↔ ∃ B, forbids n f m C B ∧
      ∀ w < m, Axis d (regionOf n C (B w)) := by
  classical
  constructor
  · rintro ⟨msg,budget,trees⟩
    let B (w : ℕ) (T : Finset ℕ) := T ⊆ C ∧ T.card ≤ 2 ∧
      ∀ D ∈ code n f msg w, ¬ T ⊆ D
    refine ⟨B,⟨fun w _ T h => ⟨h.1,h.2.1⟩,?_⟩,?_⟩
    · intro D h
      exact ⟨msg D,budget D h,fun T b => b.2.2 D (mem_filter.mpr ⟨h,rfl⟩)⟩
    intro w a
    apply restrictAxis (trees w a misses (by simp))
    rintro x y ⟨u,v⟩
    let T := needSet n C x y
    have sz : T ⊆ C ∧ T.card ≤ 2 := by
      unfold T needSet
      split
      · exact ⟨inter_subset_left,(card_le_card inter_subset_right).trans
          ((card_insert_le ..).trans (by simp))⟩
      · simp
    by_contra h
    apply v T _ (Subset.refl _)
    refine ⟨sz.1,sz.2,?_⟩
    intro D hd a
    exact h ⟨D,hd,(needSpec ..).mpr ⟨u,a⟩⟩
  · rintro ⟨B,⟨_,cover⟩,t⟩
    let msg (D : Finset ℕ) := if h : D ∈ faults n f then (cover D h).choose else 0
    have spec (D) (h : D ∈ faults n f) : msg D < m ∧ permit (B (msg D)) D := by
      simp only [msg,dif_pos h]
      exact (cover D h).choose_spec
    refine ⟨msg,fun D h => (spec D h).1,?_⟩
    intro w a F hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · apply restrictAxis allHit
      rintro x y ⟨D,_,i,z,e⟩
      exact ⟨i,(mem_sdiff.mp z).1,e⟩
    apply restrictAxis (t w a)
    rintro x y ⟨D,z,e⟩
    obtain ⟨u,v⟩ := (needSpec ..).mp e
    obtain ⟨d,rfl⟩ := mem_filter.mp z
    exact ⟨u,fun T b r => (spec D d).2 T b (r.trans v)⟩

theorem raiseAxis {d : ℕ} {A : Region} (t : Axis d A) : Axis (d+1) A :=
  Axis.row 0 (restrictAxis t fun _ _ h => h.1) (restrictAxis t fun _ _ h => h.1)

theorem fullHit13 : Axis 13 (hits 112 (install 1)) := raiseAxis (hitScale 0)

theorem sizeFour {m : ℕ} (q : costCover 112 6 13 m (install 1)) : 4 ≤ m := by
  obtain ⟨msg,b,x⟩ := q
  exact fewReports (t:=0) (n:=112) (m:=m) rfl msg (fun D => install 1 \ D) b
    (fun _ _ _ h => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
    (fun w a => x w a misses (by simp))

#print axioms forbiddenCriterion
#print axioms sizeFour
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
