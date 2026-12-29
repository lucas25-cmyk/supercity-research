import Concentration
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2000000

/-- Edges for which at least one endpoint lies outside the private part. -/
def charged (F : Finset (ℕ × ℕ)) (P : Finset ℕ) :=
  F.filter fun e => ¬(e.1 ∈ P ∧ e.2 ∈ P)

theorem directedCount (F : Finset (ℕ × ℕ)) (ord : ∀ e ∈ F, e.1 < e.2)
    (K : Finset (ℕ × ℕ)) (sub : F ⊆ K)
    (symm : ∀ e ∈ K, e.swap ∈ K) :
    2 * F.card ≤ K.card := by
  have eq : (F.image Prod.swap).card = F.card :=
    card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.swap h)
  have d : Disjoint F (F.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e f he
    obtain ⟨s,g,rfl⟩ := mem_image.mp he
    exact Nat.lt_asymm (ord _ g) (ord _ f)
  have h : F ∪ F.image Prod.swap ⊆ K := by
    intro e m
    rcases mem_union.mp m with h|h
    · exact sub h
    obtain ⟨s,g,rfl⟩ := mem_image.mp h
    exact symm s (sub g)
  have := card_le_card h
  rw [card_union_of_disjoint d, eq] at this
  omega

theorem payPrivate (F : Finset (ℕ × ℕ)) (P : Finset ℕ)
    (ord : ∀ e ∈ F, e.1 < e.2) :
    2*F.card ≤ P.card * (P.card-1) + 2*(charged F P).card := by
  let I := F.filter fun e => e.1 ∈ P ∧ e.2 ∈ P
  have u : I ⊆ P.offDiag := by
    intro e f
    obtain ⟨g,h⟩ := mem_filter.mp f
    exact mem_offDiag.mpr ⟨h.1,h.2,(ord _ g).ne⟩
  have t := directedCount I (fun e h => ord e (mem_filter.mp h).1) _ u
    (fun e h => by simp only [mem_offDiag,Prod.fst_swap,Prod.snd_swap] at *; grind)
  rw [offDiag_card] at t
  have b : F ⊆ I ∪ charged F P := by
    intro e h
    simp only [I,charged,mem_union,mem_filter]
    tauto
  have := (card_le_card b).trans (card_union_le ..)
  rw [Nat.mul_sub,Nat.mul_one]
  omega

/-- The same internal shared edge cannot be paid for twice. -/
theorem commonCharge (B C : Finset (ℕ × ℕ)) (P Q H D : Finset ℕ)
    (ord : ∀ e ∈ B ∪ C, e.1 < e.2)
    (dis : Disjoint B C)
    (room : ∀ e ∈ charged B P ∪ charged C Q,
      (e.1 ∈ H ∧ e.2 ∈ H) ∨ (e.1 ∈ H ∧ e.2 ∈ D) ∨ (e.1 ∈ D ∧ e.2 ∈ H)) :
    2*((charged B P).card + (charged C Q).card) ≤
      H.card * (H.card - 1) + 2*H.card*D.card := by
  let J := charged B P ∪ charged C Q
  have o : ∀ e ∈ J, e.1 < e.2 := by
    intro e h
    exact ord e ((union_subset_union (filter_subset _ B) (filter_subset _ C)) h)
  have s : J ⊆ H.offDiag ∪ (H ×ˢ D) ∪ (D ×ˢ H) := by
    intro e h
    have t := room e h
    have u := (o _ h).ne
    simp only [mem_union,mem_product,mem_offDiag]
    tauto
  have r := directedCount J o _ s (fun e h => by
    simp only [mem_union,mem_product,mem_offDiag,Prod.fst_swap,Prod.snd_swap] at h ⊢
    grind)
  have d : Disjoint (charged B P) (charged C Q) :=
    Disjoint.mono (filter_subset ..) (filter_subset ..) dis
  unfold J at r
  rw [card_union_of_disjoint d] at r
  have h := r.trans (card_union_le ..)
  have t := card_union_le H.offDiag (H ×ˢ D)
  rw [offDiag_card,card_product] at t
  rw [card_product,Nat.mul_comm D.card] at h
  rw [Nat.mul_assoc, Nat.mul_sub, Nat.mul_one]
  omega


/-- Name a triangle colour avoiding site 83 last. The cost inputs
are conclusions of the separate circuit evaluation. -/
theorem unionTwenty (x y z h B C E : ℤ)
    (a : 10 ≤ x) (b : 10 ≤ y) (c : 10 ≤ z)
    (u : 35 ≤ x+B) (v : 35 ≤ y+C) (w : 30 ≤ E) (w' : z = 10 → 36 ≤ E)
    (room : 2*(B+C+E) + h*(h-1) ≤ x*(x-1)+y*(y-1)+z*(z-1)) :
    20 ≤ x+y+z-h := by
  by_contra! sm
  have d : 0 ≤ h-(x+y+z-19) := by omega
  have t : 0 ≤ h+(x+y+z-19)-1 := by omega
  have ee : 41 ≤ z+E := by omega
  nlinarith [mul_nonneg d t,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
    mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]

theorem allAvoid (x y z h B C E : ℤ)
    (a : 10 ≤ x) (b : 10 ≤ y) (c : 10 ≤ z)
    (u : 30 ≤ B) (v : 30 ≤ C) (w : 30 ≤ E)
    (u' : x = 10 → 36 ≤ B) (v' : y = 10 → 36 ≤ C)
    (room : 2*(B+C+E) + h*(h-1) ≤ x*(x-1)+y*(y-1)+z*(z-1)) :
    21 ≤ x+y+z-h := by
  by_contra! sm
  have d : 0 ≤ h-(x+y+z-20) := by omega
  have t : 0 ≤ h+(x+y+z-20)-1 := by omega
  have p : 1 ≤ (x-10)*(y-10) ∨ 31 ≤ B+C-30 := by
    by_cases q : x = 10 ∨ y = 10
    · right; omega
    left
    have a' : 1 ≤ x-10 := by omega
    have b' : 1 ≤ y-10 := by omega
    simpa using mul_le_mul a' b' (by norm_num) (by omega)
  rcases p with p|p <;>
    nlinarith [mul_nonneg d t,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]

/-- Numeric consequences of the separate right-only circuit.
The numbers x,y below count private vertices in the two padded sets.
t,u count their tail sites. r,s count edges not internal to those sets. -/
def outsideLaw (x t r : ℕ) : Prop :=
  (x = 8 → 5 ≤ r) ∧ (x = 8 → 1 ≤ t → 6 ≤ r) ∧
  (x = 9 → 1 ≤ r) ∧ (x = 9 → 2 ≤ t → 3 ≤ r) ∧ (x = 9 → 3 ≤ t → 6 ≤ r)

theorem mixedRemainder (a b c h x y t u r s : ℕ)
    (dim : a+b+c = 32+h) (ha : 10 ≤ a ∧ a ≤ 12)
    (hh : 2 ≤ h ∧ a+h ≤ 15) (bc : b ≤ c)
    (xp : b = x+h) (yp : c = y+h)
    (scan : (a = 10 → 13 ≤ b) ∧ (a = 11 → 12 ≤ b) ∧ (a = 12 → 10 ≤ b))
    (small : a = 12 → b = 10 → False)
    (tail : (a = 10 → 16 ≤ t+c ∧ 16 ≤ u+b) ∧
            (a = 11 → 14 ≤ t+c ∧ 14 ≤ u+b))
    (p : outsideLaw x t r) (q : outsideLaw y u s)
    (cap : (h = 2 → r+s ≤ 3) ∧ (h = 3 → r+s ≤ 6) ∧ (a = 12 → r+s ≤ 3) ∧
           (h = 4 → a = 11 → r+s ≤ 6) ∧ (r+s ≤ 10))
    (pair : x=9 → y=9 → ((h=2 → 4 ≤ r+s) ∧
      (h=3 → 2 ≤ t → 2 ≤ u → 3 = r → 3 = s → False))) :
    False := by
  have cases :
      (a=10 ∧ b=13 ∧ c=13 ∧ h=4 ∧ x=9 ∧ y=9) ∨
      (a=10 ∧ b=13 ∧ c=14 ∧ h=5 ∧ x=8 ∧ y=9) ∨
      (a=11 ∧ b=12 ∧ c=12 ∧ h=3 ∧ x=9 ∧ y=9) ∨
      (a=11 ∧ b=12 ∧ c=13 ∧ h=4 ∧ x=8 ∧ y=9) ∨
      (a=12 ∧ b=11 ∧ c=11 ∧ h=2 ∧ x=9 ∧ y=9) ∨
      (a=12 ∧ b=11 ∧ c=12 ∧ h=3 ∧ x=8 ∧ y=9) := by
    clear tail p q cap pair
    have e : a = 10 ∨ a = 11 ∨ a = 12 := by omega
    rcases e with e|e|e
    · have k : h = 4 ∨ h = 5 := by omega
      rcases k with k|k
      · left; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
      · right; left; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
    · right; right
      have k : h = 3 ∨ h = 4 := by omega
      rcases k with k|k
      · left; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
      · right; left; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
    · right; right; right; right
      have bn : b ≠ 10 := small e
      have bb : 11 ≤ b := by have q := scan.2.2 e; omega
      have k : h = 2 ∨ h = 3 := by omega
      rcases k with k|k
      · left; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
      · right; exact ⟨e,by omega,by omega,k,by omega,by omega⟩
  clear dim ha hh bc xp yp scan small
  rcases cases with cc|cc|cc|cc|cc|cc <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := cc <;>
    simp [outsideLaw] at p q tail pair cap <;> omega

#print axioms directedCount
#print axioms payPrivate
#print axioms commonCharge
#print axioms unionTwenty
#print axioms allAvoid
#print axioms mixedRemainder
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
