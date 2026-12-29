import SmallDecoder
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
def solveCPU (F : Field) (n h : ℕ) (w : ℕ → ℕ) (k : ℕ) :=
  (cpu F w (decoder n h) k 0 none (emptyState n)).map (fun a => a.frame.incumbent)
theorem uniformTime (F : Field) (n h : ℕ) (w : ℕ → ℕ) (k : ℕ) :
    solveCPU F n h w k = if 2*ticks n h ≤ k then some (fast F n w h) else none := by
  obtain ⟨a,b⟩ := decoderOK n h
  rw [solveCPU,cpuSpec F w _ (program n h) _ _ _ (by omega)
    (fun i hi => by rw [Nat.zero_add];exact b i (by omega)),codeTime]
  split <;> simp [machineEq]
theorem cpuBound (n h : ℕ) :
    2*ticks n h ≤ 160*(n+2)^10*(limit n+1) := by
  have ht := Nat.mul_le_mul_left 2 ((timeBound n h).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (min_le_right h (limit n)))))
  refine ht.trans (le_of_eq ?_)
  rw [Nat.succ_eq_add_one]
  ring
theorem cpuOptimal {z : Result n}
    (e : solveCPU F n d w (2*ticks n d) = some (some z)) :
    Valid F w d (design z) ∧ ∀ P, P ⊆ range n → robust F n d P → resultCost z ≤ price w P := by
  rw [uniformTime,if_pos le_rfl] at e
  exact fastSound (Option.some.inj e)
theorem cpuNone (F : Field) (n h : ℕ) (w : ℕ → ℕ) :
    solveCPU F n h w (2*ticks n h) = some none ↔ ¬∃ P, P ⊆ range n ∧ robust F n h P := by
  rw [uniformTime,if_pos le_rfl,Option.some.injEq,fastNone]
theorem cpuReads {z : Result n} {S : ℕ → Prop} {x y : ℕ} {get : Reader}
    (e : solveCPU F n d w (2*ticks n d) = some (some z))
    (s : spans n S x y) (h : Reads n S get) (first : Bool)
    (hit : first = true → alarm (design z).mask S ∨ F x y = true)
    (miss : first = false → ¬alarm (design z).mask S) :
    (controller (design z) first get).out = (x,y) ∧
    (controller (design z) first get).work ≤ d+1 := by
  have v := (cpuOptimal e).1.2.2
  cases first
  · have a := walks s h (design z).negativeTree
    exact ⟨a.1.trans (v.2.2 _ _ ((missImage ..).mpr ⟨S,s,miss rfl⟩)),Nat.succ_le_succ (a.2.trans v.2.1)⟩
  have u : worlds n x y := by
    rcases s with ⟨a,b,_⟩|⟨g,_⟩
    · exact Or.inr ⟨a,b⟩
    exact Or.inl g
  have a := walks s h (design z).positive
  exact ⟨a.1.trans (v.1.2 _ _ ((hit rfl).elim (fun p => Or.inr ((hitImage ..).mpr ⟨S,s,p⟩))
    (fun p => Or.inl ⟨u,p⟩))),Nat.succ_le_succ (a.2.trans v.1.1)⟩
#print axioms uniformTime
#print axioms cpuBound
#print axioms cpuOptimal
#print axioms cpuNone
#print axioms cpuReads
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
