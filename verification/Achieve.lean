import BaseTrees
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2400000
theorem cardInstall (r : ℕ) : (install r).card = 41*r := by
  have a : install r = range (9*r) ∪ Ico (80*r) (112*r) := by
    ext
    simp only [install,mem_filter,mem_range,mem_union,mem_Ico]
    omega
  have dis : Disjoint (range (9*r)) (Ico (80*r) (112*r)) := by
    apply disjoint_left.mpr
    simp only [mem_range,mem_Ico]
    intros
    omega
  rw [a,card_union_of_disjoint dis,card_range,Nat.card_Ico]
  omega

theorem hitScale (t : ℕ) : Axis (2*t+12) (hits (112*2^t) (install (2^t))) := by
  apply restrictAxis (refineTree hitBase t)
  rintro x y ⟨i,a,b,c⟩
  obtain ⟨_,e⟩ := mem_filter.mp a
  have pos := Nat.two_pow_pos t
  have u := Nat.div_mul_le_self x (2^t)
  have v := Nat.div_mul_le_self y (2^t)
  have z : x/2^t+y/2^t<112 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^t)
    rw [add_mul]
    omega
  have f : x/2^t<9 ∨ y/2^t<32 := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.div_lt_iff_lt_mul pos]
    omega
  exact ⟨Nat.zero_le _,lt_of_le_of_lt (Nat.le_add_right _ _) z,Nat.zero_le _,lt_of_le_of_lt (Nat.le_add_left _ _) z,Or.inl (by simp [inside,z,f])⟩

theorem missScale (t : ℕ) : Axis (2*t+12) (worlds (77*2^t)) := by
  apply restrictAxis (refineTree missBase t)
  intro x y a
  have pos := Nat.two_pow_pos t
  rcases a with h|⟨rfl,rfl⟩
  · have u := Nat.div_mul_le_self x (2^t)
    have v := Nat.div_mul_le_self y (2^t)
    have z : x/2^t+y/2^t<77 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2^t)
      rw [add_mul]
      omega
    exact ⟨Nat.zero_le _,lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_of_lt z),Nat.zero_le _,lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_succ_of_lt z),Or.inl (by simp [inside,z])⟩
  · simp [window,Nat.mul_div_cancel _ pos]

-- One bit per contact. Different outside failures can have the same word.
theorem bitmap (t : ℕ) :
    ∃ msg : Finset ℕ → ℕ,
      (∀ D ∈ faults (112*2^t) (6*2^t), msg D < 2^(41*2^t)) ∧
      ∀ w < 2^(41*2^t), ∀ F ∈ [hits,misses],
        Axis (2*t+12) (joint (112*2^t) (code (112*2^t) (6*2^t) msg w)
          (fun D => install (2^t) \ D) F) := by
  classical
  let C := install (2^t)
  have cs : C ⊆ range (112*2^t) := filter_subset ..
  have num : C.powerset.card = 2^(41*2^t) := by rw [card_powerset,cardInstall]
  let e := C.powerset.equivFinOfCardEq num
  let msg (D : Finset ℕ) := (e ⟨C ∩ D,mem_powerset.mpr inter_subset_left⟩).val
  refine ⟨msg,fun _ _ => Fin.isLt _,?_⟩
  intro w hw F hf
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
  have small := (memFault.mp (mem_filter.mp d).1).2
  have sz : 112*2^t - (C \ D).card ≤ 77*2^t := by
    have b := card_le_card (show D∩C ⊆ D from inter_subset_left)
    rw [card_sdiff,show C.card=41*2^t from cardInstall _]
    omega
  have dec := (compress (show C \ D ⊆ range (112*2^t) from
    sdiff_subset.trans cs)).mpr (axisSmaller sz (missScale t))
  apply restrictAxis dec
  rintro x y ⟨J,a,b⟩
  have eq : msg J = msg D := (mem_filter.mp a).2.trans (mem_filter.mp d).2.symm
  have same : C ∩ J = C ∩ D := congrArg Subtype.val (e.injective (Fin.ext eq))
  have same' : C \ J = C \ D := by
    ext p
    have u := Finset.ext_iff.mp same p
    simp only [mem_inter,mem_sdiff] at u ⊢
    tauto
  rwa [← same']

theorem blindUpper (t : ℕ) (P : Finset ℕ → Finset ℕ) (F) (hf : F ∈ [hits,misses]) :
    Axis (2*t+14) (joint (112*2^t) (faults (112*2^t) (6*2^t)) P F) := by
  have a := axis (coarse (t+3))
  rw [show 14*2^(t+3) = 112*2^t by rw [pow_add];ring,
    show 2*(t+3)+8 = 2*t+14 by omega] at a
  apply restrictAxis a
  rintro x y ⟨D,_,b⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · obtain ⟨i,_,g,h⟩ := b
    exact Or.inl (by omega)
  · rcases b with h|h
    · exact Or.inr h
    · exact Or.inl h.1
#print axioms bitmap
#print axioms blindUpper
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
