import Join
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
set_option maxHeartbeats 1500000
-- A strict, charged table evaluator. The functional result is projection .out.
structure Run (α : Type) where
  out : α
  work : ℕ
variable {I A : Type}
def seqRun {B : Type} (x : Run A) (f : A → Run B) : Run B :=
  let y := f x.out
  ⟨y.out, x.work + y.work + 1⟩
def better (cost : A → ℕ) : Option A → Option A → Option A
  | none, b => b
  | some a, none => some a
  | some a, some b => if cost a ≤ cost b then some a else some b
def scan (cost : A → ℕ) (f : I → Run (Option A)) : List I → Run (Option A)
  | [] => ⟨none,1⟩
  | i::is =>
    let a := f i
    let b := scan cost f is
    ⟨better cost a.out b.out, a.work + b.work + 6⟩
def Builds (f : I → Run (Option A)) (xs : List I) (a : A) :=
  ∃ i ∈ xs, (f i).out = some a
theorem scanSound {cost : A → ℕ} {f : I → Run (Option A)} {xs : List I} {a : A}
    (e : (scan cost f xs).out = some a) : Builds f xs a := by
  induction xs with
  | nil => simp [scan] at e
  | cons i xs ih =>
    have z : (f i).out = some a ∨ (scan cost f xs).out = some a := by
      simp only [scan] at e
      cases u : (f i).out <;> cases v : (scan cost f xs).out <;>
        simp [u,v,better] at e ⊢ <;> (try split_ifs at e) <;> simp_all
    rcases z with k | k
    · exact ⟨i,by simp,k⟩
    obtain ⟨j,m,h⟩ := ih k
    exact ⟨j,List.mem_cons_of_mem _ m,h⟩
theorem scanBest (cost : A → ℕ) {f : I → Run (Option A)} {xs : List I} {a : A}
    (e : Builds f xs a) : ∃ b, (scan cost f xs).out = some b ∧ cost b ≤ cost a := by
  induction xs with
  | nil => simp [Builds] at e
  | cons i xs ih =>
    simp only [scan]
    obtain ⟨j,m,h⟩ := e
    rcases List.mem_cons.mp m with rfl|u
    · rw [h]
      cases (scan cost f xs).out with
      | none => exact ⟨a,rfl,le_rfl⟩
      | some b =>
        simp only [better]
        split
        · exact ⟨a,rfl,le_rfl⟩
        exact ⟨b,rfl,by omega⟩
    obtain ⟨b,p,q⟩ := ih ⟨_,u,h⟩
    rw [p]
    cases (f i).out with
    | none => exact ⟨b,rfl,q⟩
    | some z =>
      simp only [better]
      split
      · exact ⟨z,rfl,by omega⟩
      exact ⟨b,rfl,q⟩
theorem scanWork (cost : A → ℕ) (f : I → Run (Option A)) (xs : List I)
    (B : ℕ) (h : ∀ i, (f i).work ≤ B) :
    (scan cost f xs).work ≤ xs.length*(B+6)+1 := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    have := h i
    simp only [scan,List.length_cons,Nat.add_mul,one_mul]
    omega
abbrev Table (I A : Type) := List (I × Option A)
def tab (f : I → Run (Option A)) : List I → Run (Table I A)
  | [] => ⟨[],1⟩
  | i::is =>
    let a := f i
    let b := tab f is
    ⟨(i,a.out)::b.out,a.work+b.work+3⟩
def fetch [DecidableEq I] (i : I) : Table I A → Run (Option A)
  | [] => ⟨none,1⟩
  | (j,a)::tail =>
    if i = j then ⟨a,2⟩ else
      let b := fetch i tail
      ⟨b.out,b.work+2⟩
theorem fetchTab [DecidableEq I] (f : I → Run (Option A)) {xs : List I} {i : I}
    (h : i ∈ xs) : (fetch i (tab f xs).out).out = (f i).out := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    by_cases e : i=j
    · simp [tab,fetch,e]
    simp only [tab,fetch,if_neg e]
    exact ih ((List.mem_cons.mp h).resolve_left e)
theorem tabLength (f : I → Run (Option A)) (xs : List I) :
    (tab f xs).out.length = xs.length := by
  induction xs <;> simp_all [tab]
theorem tabWork (f : I → Run (Option A)) (xs : List I)
    (B : ℕ) (h : ∀ i, (f i).work ≤ B) :
    (tab f xs).work ≤ xs.length*(B+3)+1 := by
  induction xs with
  | nil => simp [tab]
  | cons i xs ih =>
    have := h i
    simp only [tab,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem fetchWork [DecidableEq I] (i : I) (T : Table I A) :
    (fetch i T).work ≤ 2*T.length+1 := by
  induction T with
  | nil => simp [fetch]
  | cons a T ih =>
    rcases a with ⟨j,v⟩
    simp only [fetch,List.length_cons]
    split <;> simp only <;> omega
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal
