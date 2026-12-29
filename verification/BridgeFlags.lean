import Exchange
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {F : Field} {w : ℕ → ℕ} {R : Rect n} {c : Cut n} {P Q : Mask}
variable {m : Marks n} {t : Ix n}

theorem leftBridge (q : fits (high R c) Q) (a : allowed (hi m c t) Q) :
    (∀ x y, region F (low R c) (extend (edge m) c (sig n Q)) P x y →
      region F (low R c) (edge (lo m c t)) P x y) ∧
    (pass c Q = t → ∀ x y, region F (low R c) (edge (lo m c t)) P x y →
      region F (low R c) (extend (edge m) c (sig n Q)) P x y) := by
  have h := backHigh a
  rcases c with ⟨_|_,k⟩
  · have u : ¬bypass m.2 m.1 k → (sig n Q).2.1.val ≤ t.val := by
      intro g
      by_contra! v
      obtain ⟨i,z,r⟩ := (sigX (inBank q) _).mp v
      have b : i+1 ≤ (bound (heavy m.2 m.1 k t)).val := (a i z).1
      rw [heavy,if_neg g] at b
      change i+1 ≤ (min (bound m.2) t).val at b
      exact (Nat.not_lt_of_ge r) (b.trans (min_le_right (bound m.2) t))
    have v : (bound m.1).val < k.val → (sig n Q).2.1.val = 0 := by
      intro g
      by_contra! j
      obtain ⟨i,z,_⟩ := (sigX (inBank q) 0).mp (Nat.pos_of_ne_zero j)
      have b := (h i z).2
      have r := ((inHigh ..).mp (q i z).2).2
      have y := (q i z).1
      simp [valAt] at r
      omega
    have e (x y : ℕ) (w : inside (low R (false,k)) x y) :=
      (flow _ _ _ _ _ u v y x).1 (show y < k.val from ((inLow ..).mp w).2)
    simp only [region,extend,edge,lo,pass,Bool.false_eq_true,if_false,valMax]
    constructor
    · rintro x y ⟨p,b⟩
      have j := (e x y p).1
      exact ⟨p,by tauto⟩
    rintro r x y ⟨p,b⟩
    have j := (e x y p).2 r
    exact ⟨p,by tauto⟩
  have u : ¬bypass m.1 m.2 k → (sig n Q).2.2.val ≤ t.val := by
    intro g
    by_contra! v
    obtain ⟨i,z,r⟩ := (sigY Q _).mp v
    have b : n-i ≤ (bound (heavy m.1 m.2 k t)).val := (a i z).2
    rw [heavy,if_neg g] at b
    change n-i ≤ (min (bound m.1) t).val at b
    have l : n-i ≤ t.val := b.trans (min_le_right (bound m.1) t)
    omega
  have v : (bound m.2).val < k.val → (sig n Q).2.2.val = 0 := by
    intro g
    by_contra! j
    obtain ⟨i,z,_⟩ := (sigY Q 0).mp (Nat.pos_of_ne_zero j)
    have b := (h i z).1
    have r := ((inHigh ..).mp (q i z).2).2
    simp [valAt] at r
    omega
  have e (x y : ℕ) (w : inside (low R (true,k)) x y) :=
    (flow _ _ _ _ _ u v x y).1 (show x < k.val from ((inLow ..).mp w).2)
  simp only [region,extend,edge,lo,pass,if_true,valMax]
  constructor
  · rintro x y ⟨p,b⟩
    have j := (e x y p).1
    exact ⟨p,by tauto⟩
  rintro r x y ⟨p,b⟩
  have j := (e x y p).2 r
  exact ⟨p,by tauto⟩

theorem rightBridge (F : Field) (R : Rect n) (m : Marks n) (c : Cut n) (t : Ix n) (Q : Mask) :
    region F (high R c) (edge (hi m c t)) Q = region F (high R c) (edge m) Q := by
  have e (a b : Flag n) (k : Ix n) (x : ℕ) (hx : k.val ≤ x) :
      x < (strip (heavy a b k t)).val ↔ x < (strip a).val :=
    (flow a b k t (clip n 0) (by simp [clip]) (by simp [clip]) x 0).2 hx
  funext x y
  apply propext
  simp only [region,edge,hi]
  apply and_congr_right
  intro p
  have h := ((inHigh ..).mp p).2
  rcases c with ⟨_|_,k⟩ <;> simp [valAt] at h ⊢
  · rw [e _ _ _ _ h]
  rw [e _ _ _ _ h]
#print axioms leftBridge
#print axioms rightBridge
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Diagonal.Fast.Compact
