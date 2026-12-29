import Optimizer
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}

-- The unit is a charged operation in the table model described in the article.
-- Tables are association lists. A search is charged per visited record.
theorem signsLength (n : ℕ) : (signs n).length = (n+2)^3 := by
  simp [signs,pairs,digits,List.length_product]; ring
theorem stepsLength (n : ℕ) : (steps n).length = 2*(n+2)^7 := by
  simp [steps,digits,List.length_product,signsLength]; ring
theorem cellsLength (n : ℕ) : (cells n).length = (n+2)^9 := by
  simp [cells,pairs,digits,List.length_product,signsLength]; ring
theorem buildLength (n : ℕ) (F : Field) (w : ℕ → ℕ) (d : ℕ) :
    (build n F w d).out.length = (n+2)^9 := by
  cases d <;> simp only [build,init,seqRun,nextLayer,tabLength,cellsLength]
def access (n : ℕ) := 2*(n+2)^9+1
def setup (n : ℕ) := (n+2)^9*((n+2)^3*(startBound n+6)+1+3)+1
def perLayer (n : ℕ) :=
  (n+2)^9*(2*(n+2)^7*(access n+access n+80*(n+2)^2+6)+1+3)+1
def building (n d : ℕ) := setup n + d*(perLayer n+1)
def total (n d : ℕ) :=
  building n d + ((n+2)^3*(access n+(building n d+(access n+5)+1)+1+6)+1)+1
theorem initWork (n : ℕ) (F : Field) (w : ℕ → ℕ) :
    (init n F w).work ≤ setup n := by
  unfold init setup
  rw [←cellsLength,←signsLength]
  apply tabWork
  intro a
  exact scanWork _ _ _ _ (start_work F w a)
theorem nextWork (T : Book n) (h : T.length = (n+2)^9) :
    (nextLayer T).work ≤ perLayer n := by
  unfold nextLayer perLayer
  rw [←cellsLength,←stepsLength]
  apply tabWork
  intro a
  apply scanWork
  intro g
  unfold tryStep access
  simp only
  rw [←h]
  exact Nat.add_le_add_right (Nat.add_le_add (fetchWork ..) (fetchWork ..)) _
theorem buildWork (n : ℕ) (F : Field) (w : ℕ → ℕ) (d : ℕ) :
    (build n F w d).work ≤ building n d := by
  induction d with
  | zero => simpa [build,building] using initWork n F w
  | succ d ih =>
    have z := nextWork _ (buildLength n F w d)
    unfold building at *
    simp only [build,seqRun,Nat.add_mul,one_mul]
    omega
theorem secondWork (w : ℕ → ℕ) (d : ℕ) (a : Entry n) :
    (second w d a).work ≤ building n d + (access n+5)+1 := by
  have l := fetchWork (top (sig n ∅)) (build n (negative n a.mask) w d).out
  rw [buildLength] at l
  exact Nat.add_le_add_right (Nat.add_le_add (buildWork ..) (Nat.add_le_add_right l 5)) 1
theorem trialWork (w : ℕ → ℕ) (d : ℕ) (T : Book n) (h : T.length = (n+2)^9)
    (s : Sig n) : (trial w d T s).work ≤ access n + (building n d + (access n+5)+1) + 1 := by
  have l := fetchWork (top s) T
  rw [h] at l
  unfold trial seqRun
  simp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add l
  cases (fetch (top s) T).out with
  | none => simp
  | some a => exact secondWork w d a
theorem rawWork (n : ℕ) (w : ℕ → ℕ) (d : ℕ) :
    (raw F n w d).work ≤ total n d := by
  unfold total
  rw [←signsLength]
  exact Nat.add_le_add_right (Nat.add_le_add (buildWork ..)
    (scanWork _ _ _ _ (trialWork w d _ (buildLength n (guardField n F) w d)))) 1
theorem monotoneWork (n a b : ℕ) (h : a ≤ b) : total n a ≤ total n b := by
  have u : building n a ≤ building n b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  unfold total
  exact Nat.add_le_add_right (Nat.add_le_add u (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right u _) _) _) _) _)) _)) _
theorem limitBound (n : ℕ) : limit n ≤ 2*(n+1) := by
  unfold limit
  by_cases h : n = 0
  · subst n; decide
  have a := Nat.log2_self_le h
  have b := Nat.lt_two_pow_self (n:=n.log2)
  omega
theorem polynomial (n : ℕ) (w : ℕ → ℕ) (d : ℕ) :
    (optimize F n w d).work ≤ total n (2*(n+1)) :=
  (rawWork (F:=F) n w _).trans (monotoneWork _ _ _ ((min_le_right ..).trans (limitBound n)))
theorem priceBound (w : ℕ → ℕ) (p : P ⊆ range n) :
    price w P ≤ price w (range n) := by
  exact sum_le_sum_of_subset_of_nonneg p (fun _ _ _ => Nat.zero_le _)
theorem scoreBound (n : ℕ) (w : ℕ → ℕ) (d : ℕ) (F : Field) (a : Cell n)
    (e : Entry n) (h : (fetch a (build n F w d).out).out = some e) :
    e.cost ≤ price w (range n) := by
  obtain ⟨p,_,s,_⟩ := (exactBuild n d F w).1 a.1 a.2.1 a.2.2 e h
  rw [s]
  exact priceBound w (inBank p)
def nodes : Tree n → ℕ
  | .done _ => 1
  | .fork _ l r => nodes l + nodes r + 1
theorem expansion (t : Tree n) : nodes t + 1 ≤ 2^(height t+1) := by
  induction t with
  | done => simp [nodes,height]
  | fork c l r il ir =>
    have u := il.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.succ_le_succ (le_max_left (height l) (height r))))
    have v := ir.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.succ_le_succ (le_max_right (height l) (height r))))
    rw [height,nodes,pow_succ]
    omega
theorem outputBound {z : Design n} (h : (optimize F n w d).out = some z) :
    nodes z.positive + nodes z.negativeTree + 1 ≤ 16*(n+1)^2 := by
  obtain ⟨_,_,⟨a,_⟩,⟨b,_⟩⟩ := rawSound h
  have cap2 : 2^(limit n+1) ≤ 8*(n+1)^2 := by
    have l : 2^n.log2 ≤ n+1 := by
      by_cases e : n=0
      · subst n; decide
      exact (Nat.log2_self_le e).trans (by omega)
    unfold limit
    rw [pow_succ,pow_add,pow_succ]
    calc
      _ = 8*(2^n.log2)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
  have one (t : Tree n) (l : height t ≤ min d (limit n)) : nodes t+1 ≤ 8*(n+1)^2 :=
    (expansion t).trans ((Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.succ_le_succ (l.trans (min_le_right ..)))).trans cap2)
  have := one _ a
  have := one _ b
  omega
#print axioms buildWork
#print axioms polynomial
#print axioms scoreBound
#print axioms outputBound
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
