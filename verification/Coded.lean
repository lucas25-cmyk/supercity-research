import Achieve
import Mathlib.Data.Nat.Choose.Sum
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2500000

theorem entropy (r : ℕ) : (41*r).choose (6*r) ≤ 2^(25*r) := by
  let f := fun i => 6^i * 35^(41*r-i) * (41*r).choose i
  have q := single_le_sum (f:=f) (fun i _ => Nat.zero_le (f i))
    (show 6*r ∈ range (41*r+1) from mem_range.mpr (by omega))
  unfold f at q
  have ap := add_pow (6:ℕ) 35 (41*r)
  simp only [Nat.cast_id] at ap
  rw [← ap,show 41*r-6*r=35*r by omega] at q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6^(6*r)*35^(35*r) by positivity)
  apply q.trans
  rw [pow_mul,pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

-- One padded rank works for every fault set in its fibre.
theorem coded (t : ℕ) :
    ∃ msg : Finset ℕ → ℕ,
      (∀ D ∈ faults (112*2^t) (6*2^t), msg D < (41*2^t).choose (6*2^t)) ∧
      ∀ w : ℕ, ∀ F ∈ [hits,misses],
        Axis (2*t+12) (joint (112*2^t) (code (112*2^t) (6*2^t) msg w)
          (fun D => install (2^t) \ D) F) := by
  classical
  let C := install (2^t)
  let X := faults (112*2^t) (6*2^t)
  let R := C.powersetCard (6*2^t)
  have cs : C ⊆ range (112*2^t) := filter_subset ..
  have num : R.card = (41*2^t).choose (6*2^t) := by rw [card_powersetCard,cardInstall]
  have extn (D) (d : D ∈ X) : ∃ U : ↥R, D ∩ C ⊆ U.val := by
    have q := (card_le_card (show D ∩ C ⊆ D from inter_subset_left)).trans (memFault.mp d).2
    have j : 6*2^t ≤ C.card := by rw [cardInstall];omega
    obtain ⟨u,h,a,b⟩ := exists_subsuperset_card_eq inter_subset_right q j
    exact ⟨⟨u,mem_powersetCard.mpr ⟨a,b⟩⟩,h⟩
  let e := R.equivFinOfCardEq num
  let msg (D : Finset ℕ) := if w : D ∈ X then (e (extn D w).choose).val else 0
  refine ⟨msg,fun D d => ?_,?_⟩
  · rw [show msg D = _ from dif_pos (show D ∈ X from d)]
    exact Fin.isLt _
  intro w F hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · apply restrictAxis (hitScale t)
    rintro x y ⟨D,_,i,a,b⟩
    exact ⟨i,(mem_sdiff.mp a).1,b⟩
  let L := code (112*2^t) (6*2^t) msg w
  obtain h|h := L.eq_empty_or_nonempty
  · apply Axis.leaf
    rintro x y u v ⟨D,d,_⟩ _
    exact False.elim (notMem_empty D (h ▸ d))
  obtain ⟨D,d⟩ := h
  have dx : D ∈ X := (mem_filter.mp d).1
  let U := (extn D dx).choose
  obtain ⟨su,sz⟩ := mem_powersetCard.mp U.property
  have small : 112*2^t - (C \ U.val).card ≤ 77*2^t := by
    rw [card_sdiff_of_subset su,sz,cardInstall]
    omega
  have dec := (compress (show C \ U.val ⊆ range (112*2^t) from
    sdiff_subset.trans cs)).mpr (axisSmaller small (missScale t))
  apply restrictAxis dec
  rintro x y ⟨J,a,b⟩
  have jx : J ∈ X := (mem_filter.mp a).1
  have eq : msg J = msg D := (mem_filter.mp a).2.trans (mem_filter.mp d).2.symm
  simp only [msg,dif_pos jx,dif_pos dx] at eq
  have same : (extn J jx).choose = U := e.injective (Fin.ext eq)
  have u : J ∩ C ⊆ U.val := same ▸ (extn J jx).choose_spec
  have incl : C \ U.val ⊆ C \ J := by
    intro p hp
    obtain ⟨a₁,a₂⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨a₁,fun z => a₂ (u (mem_inter.mpr ⟨z,a₁⟩))⟩
  rcases b with z|⟨v,l,r⟩
  · exact Or.inl z
  · exact Or.inr ⟨v,fun z => l (incl z),fun z => r (incl z)⟩
#print axioms entropy
#print axioms coded
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
