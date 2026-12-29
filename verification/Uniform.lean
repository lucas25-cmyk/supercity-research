import Decoder
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

-- One cycle to decode at pc, one to execute. Termination is a state predicate.
def cpu (F : Field) (w : ℕ → ℕ) (t : Tape (Op n)) :
    ℕ → ℕ → Option (Op n) → State n → Option (State n)
  | fuelLeft, pc, none, a =>
    if pc < t.len then
      match fuelLeft with
      | 0 => none
      | k+1 => cpu F w t k (pc+1) (some (t.get pc)) a
    else some a
  | 0, _, some _, _ => none
  | k+1, pc, some i, a => cpu F w t k pc none (tick F w a i)

theorem cpuSpec (F : Field) (w : ℕ → ℕ) (t : Tape (Op n))
    (c : Code n) (pc : ℕ) (a : State n) (k : ℕ)
    (len : pc+c.length=t.len)
    (elm : ∀ i, i<c.length → c[i]? = some (t.get (pc+i))) :
    cpu F w t k pc none a = if 2*c.length ≤ k then some (exec F w a c) else none := by
  induction c generalizing pc a k with
  | nil =>
    have z : pc=t.len := len
    cases k <;> simp [cpu,z,exec]
  | cons i l ih =>
    rw [List.length_cons] at len
    have lt : pc < t.len := by omega
    have eq : t.get pc = i := (Option.some.inj (elm 0 (by simp))).symm
    have tail (j : ℕ) (h : j<l.length) : l[j]? = some (t.get (pc+1+j)) := by
      rw [show pc+1+j=pc+(j+1) by omega]
      exact elm (j+1) (by simp [h])
    match k with
    | 0 => rw [cpu,if_pos lt,if_neg (by rw [List.length_cons];omega)]
    | 1 => rw [cpu,if_pos lt,cpu,if_neg (by rw [List.length_cons];omega)]
    | k+2 =>
      rw [cpu,if_pos lt]
      change cpu F w t (k+1) (pc+1) (some (t.get pc)) a = _
      rw [eq,cpu,ih (pc+1) _ _ (by omega) tail,List.length_cons]
      by_cases j : 2*l.length ≤ k
      · rw [if_pos j,if_pos (by omega)]; rfl
      rw [if_neg j,if_neg (by omega)]
def solveCPU (F : Field) (n h : ℕ) (w : ℕ → ℕ) (k : ℕ) :=
  (cpu F w (decoder n h) k 0 none (emptyState n)).map (fun a => a.frame.incumbent)
theorem uniformTime (F : Field) (n h : ℕ) (w : ℕ → ℕ) (k : ℕ) :
    solveCPU F n h w k = if 2*ticks n h ≤ k then some (fast F n w h) else none := by
  obtain ⟨a,b⟩ := decoderOK n h
  rw [solveCPU,cpuSpec F w _ (program n h) _ _ _ (by omega)
    (fun i hi => by rw [Nat.zero_add];exact b i (by omega)),codeTime]
  split <;> simp [machineEq]
theorem cpuBound (n h : ℕ) :
    2*ticks n h ≤ 100*(n+2)^13*(limit n+1) := by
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
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
