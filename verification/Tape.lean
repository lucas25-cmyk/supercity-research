import Cycles
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {E : Pair n} {P : Mask} {s : Sig n}


-- Random access to a stream without building its list.
structure Tape (A : Type) where
  len : ℕ
  get : ℕ → A
namespace Tape
variable {A B : Type} {a : Tape A} {b : Tape B} {l : List A} {r : List B}
def Models (t : Tape A) (xs : List A) :=
  t.len = xs.length ∧ ∀ i, i < t.len → xs[i]? = some (t.get i)
def rep (k : ℕ) (x : A) : Tape A := ⟨k,fun _ => x⟩
def one (x : A) := rep 1 x
def cat (a b : Tape A) : Tape A :=
  ⟨a.len + b.len,fun i => if i < a.len then a.get i else b.get (i-a.len)⟩
def rev (a : Tape A) : Tape A := ⟨a.len,fun i => a.get (a.len-1-i)⟩
def mapT (f : A → B) (a : Tape A) : Tape B := ⟨a.len,fun i => f (a.get i)⟩
def bindT (a : Tape A) (k : ℕ) (f : A → Tape B) : Tape B :=
  ⟨a.len*k,fun i => (f (a.get (i/k))).get (i%k)⟩
def prodT (a : Tape A) (b : Tape B) := bindT a b.len (fun x => mapT (Prod.mk x) b)
theorem repOK (k : ℕ) (x : A) : Models (rep k x) (List.replicate k x) := by
  simp [Models,rep,List.getElem?_replicate]
theorem oneOK (x : A) : Models (one x) [x] := repOK 1 x
theorem Models.catOK {b : Tape A} {r : List A} (ha : Models a l) (hb : Models b r) :
    Models (cat a b) (l++r) := by
  refine ⟨by simp [cat,ha.1,hb.1],?_⟩
  intro i hi
  change i < a.len+b.len at hi
  simp only [cat]
  split
  · rw [List.getElem?_append_left (by have := ha.1;omega)]
    exact ha.2 i (by assumption)
  · rw [List.getElem?_append_right (by have := ha.1;omega),← ha.1]
    exact hb.2 _ (by omega)
theorem Models.revOK (h : Models a l) : Models (rev a) l.reverse := by
  refine ⟨by simp [rev,h.1],?_⟩
  intro i hi
  change i < a.len at hi
  rw [List.getElem?_reverse (h.1 ▸ hi),← h.1]
  exact h.2 _ (by omega)
theorem Models.mapOK (h : Models a l) (f : A → B) : Models (mapT f a) (l.map f) := by
  refine ⟨by simp [mapT,h.1],?_⟩
  intro i hi
  rw [List.getElem?_map,h.2 i hi];rfl
theorem Models.bindOK (ha : Models a l) {f : A → Tape B} {g : A → List B} {k : ℕ}
    (hh : ∀ x, Models (f x) (g x)) (hw : ∀ x, (f x).len = k) :
    Models (bindT a k f) (l.flatMap g) := by
  induction l generalizing a with
  | nil =>
    have z : a.len=0 := ha.1
    simp [Models,bindT,z]
  | cons x xs ih =>
    let b : Tape A := ⟨xs.length,fun i => a.get (i+1)⟩
    have z : a.len = xs.length + 1 := ha.1
    have hx : a.get 0 = x := (Option.some.inj (ha.2 0 (by omega))).symm
    have h : Models b xs := by
      refine ⟨rfl,?_⟩
      intro i hi
      change i < xs.length at hi
      exact ha.2 (i+1) (by omega)
    have q := ih h
    have len : (g x).length=k := (hh x).1.symm.trans (hw x)
    rw [List.flatMap_cons]
    refine ⟨?_,?_⟩
    · rw [List.length_append,len,← q.1]
      simp only [bindT,b,z,Nat.succ_mul,Nat.add_comm]
    intro i hi
    change i < a.len*k at hi
    have hk : k>0 := by by_contra! hz; rw [show k=0 by omega,mul_zero] at hi;omega
    change _ = some ((f (a.get (i/k))).get (i%k))
    by_cases t : i<k
    · rw [List.getElem?_append_left (by omega),Nat.div_eq_of_lt t,hx,Nat.mod_eq_of_lt t]
      exact (hh x).2 i (by rw [hw];exact t)
    rw [List.getElem?_append_right (by omega),len]
    have u : i-k < b.len*k := by
      rw [z,Nat.succ_mul] at hi
      change i-k < xs.length*k
      omega
    rw [q.2 (i-k) u]
    have eq : i-k+k*1=i := by omega
    have e := Nat.add_mul_div_left (i-k) 1 hk
    have e' := Nat.add_mul_mod_self_left (i-k) k 1
    rw [eq] at e e'
    rw [e,e'];rfl
theorem Models.prodOK (ha : Models a l) (hb : Models b r) :
    Models (prodT a b) (l ×ˢ r) := by
  exact ha.bindOK (fun x => hb.mapOK (Prod.mk x)) (fun _ => rfl)
def digitT (n : ℕ) : Tape (Ix n) := ⟨n+2,Fin.ofNat (n+2)⟩
theorem digitOK (n : ℕ) : Models (digitT n) (digits n) := by
  refine ⟨by simp [digitT,digits],?_⟩
  intro i hi
  change i < n+2 at hi
  rw [List.getElem?_eq_getElem (by simpa [digits] using hi)]
  congr 1
  apply Fin.ext
  simp [digits,digitT,List.getElem_finRange,Fin.ofNat,Nat.mod_eq_of_lt hi]
def rangeT (k : ℕ) : Tape ℕ := ⟨k,id⟩
theorem rangeOK (k : ℕ) : Models (rangeT k) (List.range k) :=
  ⟨by simp [rangeT],fun _ h => List.getElem?_range h⟩
end Tape
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast
