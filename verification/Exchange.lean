import Extension
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}

abbrev Flag (n : ℕ) := Bool × Ix n
abbrev Marks (n : ℕ) := Flag n × Flag n
def strip (a : Flag n) : Ix n := if a.1 then a.2 else clip n 0
def bound (a : Flag n) : Ix n := if a.1 then clip n (n+1) else a.2
def edge (m : Marks n) : Pair n := (strip m.1,strip m.2)
def allowed (m : Marks n) (P : Mask) :=
  ∀ i ∈ P, i+1 ≤ (bound m.2).val ∧ n-i ≤ (bound m.1).val
instance (m : Marks n) (P : Mask) : Decidable (allowed m P) := by unfold allowed; infer_instance
def bypass (a b : Flag n) (k : Ix n) :=
  k.val ≤ (strip a).val ∨ (bound b).val < k.val
instance (a b : Flag n) (k : Ix n) : Decidable (bypass a b k) := by unfold bypass;infer_instance
def light (a b : Flag n) (k t : Ix n) : Flag n :=
  if bypass a b k then b else (true,max (strip b) t)
def heavy (a b : Flag n) (k t : Ix n) : Flag n :=
  if bypass a b k then a else (false,min (bound a) t)
def lo (m : Marks n) (c : Cut n) (t : Ix n) : Marks n :=
  if c.1 then (m.1,light m.1 m.2 c.2 t) else (light m.2 m.1 c.2 t,m.2)
def hi (m : Marks n) (c : Cut n) (t : Ix n) : Marks n :=
  if c.1 then (heavy m.1 m.2 c.2 t,m.2) else (m.1,heavy m.2 m.1 c.2 t)
def pass (c : Cut n) (P : Mask) : Ix n :=
  if c.1 then (sig n P).2.2 else (sig n P).2.1

-- u is the primary coordinate plus one, v the transverse coordinate plus one.
theorem caps (a b : Flag n) (k t : Ix n) (u v : ℕ) (hu : u ≤ n) :
    (u ≤ k.val → (u ≤ (bound (light a b k t)).val ↔ u ≤ (bound b).val)) ∧
    ((v ≤ (bound a).val ∧ v ≤ t.val) → v ≤ (bound (heavy a b k t)).val) ∧
    (v ≤ (bound (heavy a b k t)).val → v ≤ (bound a).val) := by
  by_cases e : bypass a b k
  · simp [light,heavy,e];tauto
  rw [light,heavy,if_neg e,if_neg e]
  have f : (bound (true,max (strip b) t)).val=n+1 := by simp [bound,clip]
  have g : (bound (false,min (bound a) t)).val = min (bound a).val t.val := by
    change (min (bound a) t).val = _;simp [min_def]; split <;> rfl
  rw [f,g]
  unfold bypass at e
  omega

-- Exact transfer for the true transverse extent. Larger guesses are safe.
theorem flow (a b : Flag n) (k t r : Ix n)
    (hr : ¬bypass a b k → r.val ≤ t.val)
    (hz : (bound b).val < k.val → r.val = 0) (x y : ℕ) :
    (x < k.val →
      ((x < (strip a).val ∨ y < max (strip b).val r.val) →
       (x < (strip a).val ∨ y < (strip (light a b k t)).val)) ∧
      (r=t → ((x < (strip a).val ∨ y < (strip (light a b k t)).val) →
        (x < (strip a).val ∨ y < max (strip b).val r.val)))) ∧
    (k.val ≤ x → (x < (strip (heavy a b k t)).val ↔ x < (strip a).val)) := by
  by_cases e : bypass a b k
  · rw [light,heavy,if_pos e,if_pos e]
    unfold bypass at e
    omega
  have h := hr e
  rw [light,heavy,if_neg e,if_neg e]
  have l : strip (true,max (strip b) t) = max (strip b) t := rfl
  have j : (strip (false,min (bound a) t)).val = 0 := by simp [strip,clip]
  rw [l,valMax,j]
  simp only [lt_max_iff,Fin.ext_iff]
  unfold bypass at e
  omega

variable {m : Marks n} {t : Ix n}
theorem partLow (p : fits (low R c) P) :
    allowed (lo m c t) P ↔ allowed m P := by
  rcases c with ⟨_|_,k⟩ <;> unfold allowed <;>
    apply forall_congr' <;> intro i <;> apply forall_congr' <;> intro z <;>
    have h := (inLow ..).mp (p i z).2 <;> have u := (p i z).1 <;>
    simp only [lo,valAt,if_true,Bool.false_eq_true,if_false] at h ⊢
  · exact and_congr Iff.rfl ((caps m.2 m.1 k t (n-i) 0 (by omega)).1 (by omega))
  exact and_congr_left' ((caps m.1 m.2 k t (i+1) 0 u).1 (by omega))
theorem partHigh (p : fits (high R c) Q) (a : allowed m Q) : allowed (hi m c (pass c Q)) Q := by
  intro i z
  obtain ⟨u,v⟩ := a i z
  have x := (p i z).1
  rcases c with ⟨_|_,k⟩
  · exact ⟨(caps m.2 m.1 k _ 0 (i+1) (by omega)).2.1
      ⟨u,(sigX (inBank p) i).mpr ⟨i,z,le_rfl⟩⟩,v⟩
  exact ⟨u,(caps m.1 m.2 k _ 0 (n-i) (by omega)).2.1
    ⟨v,by have := (sigY (n:=n) Q (n-1-i)).mpr ⟨i,z,by omega⟩;simp [pass];omega⟩⟩
theorem backHigh (a : allowed (hi m c t) Q) : allowed m Q := by
  intro i z
  rcases c with ⟨_|_,k⟩
  · exact ⟨(caps m.2 m.1 k t 0 (i+1) (by omega)).2.2 (a i z).1,(a i z).2⟩
  exact ⟨(a i z).1,(caps m.1 m.2 k t 0 (n-i) (by omega)).2.2 (a i z).2⟩
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
