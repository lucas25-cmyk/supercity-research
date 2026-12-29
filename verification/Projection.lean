import Forbidden
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 1200000

/-- The same collection of right-side restrictions works at any intermediate
bank with a sufficient hit tree. Only the failures in the smaller set need to
be visible to the encoder. -/
theorem projectEncoder {n f d m : ℕ} {C R : Finset ℕ} {B : ℕ → Finset ℕ → Prop}
    (sub : R ⊆ C) (allHit : Axis d (hits n C)) (ok : forbids n f m R B)
    (trees : ∀ w < m, Axis d (regionOf n R (B w))) :
    ∃ msg : Finset ℕ → ℕ, (∀ D, msg D = msg (D ∩ R)) ∧
      (∀ D ∈ faults n f, msg D < m) ∧
      ∀ w < m, ∀ F ∈ [hits,misses], Axis d (joint n (code n f msg w) (fun D => C \ D) F) := by
  classical
  have good (D : Finset ℕ) (h : D ∈ faults n f) : D ∩ R ∈ faults n f := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp a)),
      (card_le_card inter_subset_left).trans b⟩
  let choose (D : Finset ℕ) := if h : D ∈ faults n f then (ok.2 D h).choose else 0
  let msg (D : Finset ℕ) := choose (D ∩ R)
  have spec (D) (h : D ∈ faults n f) : msg D < m ∧ permit (B (msg D)) (D ∩ R) := by
    simp only [msg,choose,dif_pos (good D h)]
    exact (ok.2 _ (good D h)).choose_spec
  refine ⟨msg,?_,fun D h => (spec D h).1,?_⟩
  · intro D
    simp [msg,inter_assoc]
  intro w a F hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · apply restrictAxis allHit
    rintro x y ⟨D,_,i,z,e⟩
    exact ⟨i,(mem_sdiff.mp z).1,e⟩
  apply restrictAxis (trees w a)
  rintro x y ⟨D,z,e⟩
  obtain ⟨u,v⟩ := (needSpec ..).mp e
  obtain ⟨b,rfl⟩ := mem_filter.mp z
  refine ⟨u,fun T bad h => (spec D b).2 T bad ?_⟩
  have mono : needSet n R x y ⊆ needSet n C x y := by
    unfold needSet
    split
    · exact inter_subset_inter sub (Subset.refl _)
    · exact Subset.refl _
  exact subset_inter ((h.trans mono).trans v) (ok.1 _ (spec D b).1 T bad).1

theorem bankTransfer {n f d m : ℕ} {C R : Finset ℕ}
    (sub : R ⊆ C) (allHit : Axis d (hits n C))
    (reader : costCover n f d m R) : costCover n f d m C := by
  have hit : Axis d (hits n R) := by
    apply restrictAxis allHit
    rintro x y ⟨i,z,e⟩
    exact ⟨i,sub z,e⟩
  obtain ⟨B,h,t⟩ := (forbiddenCriterion hit).mp reader
  obtain ⟨msg,_,b,q⟩ := projectEncoder sub allHit h t
  exact ⟨msg,b,q⟩

#print axioms projectEncoder
#print axioms bankTransfer

/-- Equality case before the final finite mask enumeration. -/
theorem twentyTight (x y z h B C E : ℤ) (a : 12 ≤ x) (b : 12 ≤ y) (c : 12 ≤ z)
    (u : 24 ≤ B) (v : 24 ≤ C) (w : 30 ≤ E) (size : x+y+z-h = 20)
    (room : 2*(B+C+E) + h*(h-1) ≤ x*(x-1)+y*(y-1)+z*(z-1)) :
    x = 12 ∧ y = 12 ∧ z = 12 ∧ B = 24 ∧ C = 24 ∧ E = 30 := by
  have eq : h = x+y+z-20 := by omega
  rw [eq] at room
  have t : B+C+E+4*(x+y+z-36) ≤ 78 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  omega
#print axioms twentyTight
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
