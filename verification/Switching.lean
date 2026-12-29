import ClipEmbed
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2400000
variable {n t : ℕ} {L : Finset (Finset ℕ)} {P : Finset ℕ → Finset ℕ}

def joint (n : ℕ) (L : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ)
    (F : ℕ → Finset ℕ → Region) : Region :=
  fun x y => ∃ D ∈ L, F n (P D) x y

theorem paired {i j : ℕ} {D : Finset ℕ} (hd : D ∈ L) (ij : i≤j) (b : j<n)
    (u : i∉P D) (v : j∉P D) : joint n L P misses i (n-1-j) := by
  refine ⟨D,hd,Or.inr ⟨by omega,u,?_⟩⟩
  rwa [show n-1-(n-1-j)=j by omega]

theorem switchClass (sz : n=112*2^t)
    (domain : ∀ D ∈ L, D ⊆ range n)
    (arity : ∀ D ∈ L, D.card=6*2^t)
    (wire : ∀ D ∈ L, P D ⊆ range n \ D)
    (yes : Axis (2*t+12) (joint n L P hits))
    (no : Axis (2*t+12) (joint n L P misses)) :
    L.card ≤ (95*2^t).choose (6*2^t) := by
  classical
  obtain h|h := L.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨D₀,d₀⟩ := h
  let C := L.biUnion P
  let U := range n \ C
  have cs : C ⊆ range n := by
    intro i hi
    obtain ⟨D,d,p⟩ := mem_biUnion.mp hi
    exact (mem_sdiff.mp (wire D d p)).1
  have us : U ⊆ range n := sdiff_subset
  have skip (i : ℕ) (z : i ∈ U) (D : Finset ℕ) (d : D ∈ L) : i∉P D :=
    fun w => (mem_sdiff.mp z).2 (mem_biUnion.mpr ⟨D,d,w⟩)
  have pos : 0 < 2^t := Nat.two_pow_pos _
  have small : U.card < 80*2^t := by
    by_contra! big
    apply Nat.not_lt_of_le big
    apply clipEmbed us (Subset.refl U) (by omega) no
    intro i hi j hj ij _ _
    exact paired d₀ ij (mem_range.mp (us hj)) (skip i hi D₀ d₀) (skip j hj D₀ d₀)
  have ne : C.Nonempty := by
    by_contra! e
    simp [U,e] at small
    omega
  have yy : Axis (2*t+12) (hits n C) := by
    apply restrictAxis yes
    rintro x y ⟨p,a,b⟩
    obtain ⟨D,d,hp⟩ := mem_biUnion.mp a
    exact ⟨D,d,p,hp,b⟩
  have mass := gapMass cs ne yy
  have w : n*n=12544*2^t*2^t := by rw [sz];ring
  have v : 2*2^(2*t+12)=8192*2^t*2^t := by rw [pow_add,two_mul t,pow_add];ring
  rw [w,v] at mass
  have large : 4352*2^t*2^t <
      ∑ i ∈ keys n C, (gap n C i).card*(gap n C i).card := by
    simp only [mul_assoc] at mass ⊢
    omega
  obtain ⟨common,k,_,g⟩ := massGap (fun i => (gap n C i).card) (keys n C)
    small (gapTotal n C) large
  let G := gap n C k
  have gu : G ⊆ U := fun _ a => (mem_filter.mp a).1
  let V := L.biUnion id ∩ C
  let X := V.filter fun p => ∀ i ∈ G, p<i
  let Y := V.filter fun p => ∀ i ∈ G, i<p
  have vc : V ⊆ C := inter_subset_right
  have ev (p : ℕ) (a : p ∈ U ∪ V) : ∃ D ∈ L, p∉P D := by
    rcases mem_union.mp a with h|h
    · exact ⟨D₀,d₀,skip p h D₀ d₀⟩
    · obtain ⟨D,d,u⟩ := mem_biUnion.mp (mem_inter.mp h).1
      exact ⟨D,d,fun z => (mem_sdiff.mp (wire D d z)).2 u⟩
  have side (F : Finset ℕ) (fv : F ⊆ V)
      (dir : (∀ p ∈ F, ∀ i ∈ G, p<i) ∨ (∀ p ∈ F, ∀ i ∈ G, i<p)) :
      U.card+F.card < 80*2^t := by
    have dj : Disjoint U F := disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (vc (fv b))
    have ss : U ∪ F ⊆ range n := union_subset us (fv.trans (vc.trans cs))
    have sv : U ∪ F ⊆ U ∪ V := union_subset_union (Subset.refl _) fv
    rw [←card_union_of_disjoint dj]
    apply clipEmbed ss (gu.trans subset_union_left) g no
    intro i hi j hj ij a b
    rcases dir with l|r
    · have ju := (mem_union.mp hj).resolve_right fun z => b (l j z)
      obtain ⟨D,d,u⟩ := ev i (sv hi)
      exact paired d ij (mem_range.mp (ss hj)) u (skip j ju D d)
    · have iu := (mem_union.mp hi).resolve_right fun z => a (r i z)
      obtain ⟨D,d,u⟩ := ev j (sv hj)
      exact paired d ij (mem_range.mp (ss hj)) (skip i iu D d) u
  have x := side X (filter_subset ..) (Or.inl fun _ a => (mem_filter.mp a).2)
  have y := side Y (filter_subset ..) (Or.inr fun _ a => (mem_filter.mp a).2)
  apply classBound L arity common x y
  have cover : L.biUnion id ⊆ U ∪ X ∪ Y := by
    intro p a
    by_cases b : p ∈ C
    · have v₀ : p ∈ V := mem_inter.mpr ⟨a,b⟩
      rcases gapSide (n:=n) (k:=k) b with r|l
      · exact mem_union_right _ (mem_filter.mpr ⟨v₀,r⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v₀,l⟩))
    · obtain ⟨D,d,hp⟩ := mem_biUnion.mp a
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨domain D d hp,b⟩))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

def faults (n f : ℕ) := (range n).powerset.filter (fun D => D.card ≤ f)
theorem memFault {f : ℕ} {D : Finset ℕ} :
    D ∈ faults n f ↔ D ⊆ range n ∧ D.card ≤ f := by
  simp [faults]

def code (n f : ℕ) (msg : Finset ℕ → ℕ) (w : ℕ) :=
  (faults n f).filter fun D => msg D=w

theorem switching (t B : ℕ) (msg : Finset ℕ → ℕ)
    (budget : ∀ D ∈ faults (112*2^t) (6*2^t), msg D < 2^B)
    (wire : ∀ D ∈ faults (112*2^t) (6*2^t), P D ⊆ range (112*2^t) \ D)
    (dec : ∀ w < 2^B, ∀ F ∈ [hits,misses],
      Axis (2*t+12) (joint (112*2^t) (code (112*2^t) (6*2^t) msg w) P F)) :
    2^t ≤ B := by
  let n := 112*2^t
  let f := 6*2^t
  let pat := (range n).powersetCard f
  let grp (w : ℕ) := pat.filter (fun D => msg D=w)
  have ok (D : Finset ℕ) (d : D ∈ pat) : D ∈ faults n f := by
    obtain ⟨h,a⟩ := mem_powersetCard.mp d
    exact memFault.mpr ⟨h,a.le⟩
  apply allWords _ _ ((range (2^B)).image grp)
  · intro D d
    exact mem_biUnion.mpr ⟨grp (msg D),mem_image_of_mem _ (mem_range.mpr
      (budget D (ok D d))),mem_filter.mpr ⟨d,rfl⟩⟩
  · intro L a
    obtain ⟨w,b,rfl⟩ := mem_image.mp a
    have small (D) (e : D ∈ grp w) := mem_powersetCard.mp (mem_filter.mp e).1
    have z (F) (h : F ∈ [hits,misses]) : Axis (2*t+12) (joint n (grp w) P F) := by
      apply restrictAxis (dec w (mem_range.mp b) F h)
      rintro x y ⟨D,hd,u⟩
      obtain ⟨j,k⟩ := mem_filter.mp hd
      exact ⟨D,mem_filter.mpr ⟨ok D j,k⟩,u⟩
    exact switchClass (n:=n) rfl (fun D d => (small D d).1)
      (fun D d => (small D d).2) (fun D d => wire D (ok D (mem_filter.mp d).1))
      (z hits (by simp)) (z misses (by simp))
  · exact card_image_le.trans (by rw [card_range])

theorem blindSwitch (t d : ℕ)
    (wire : ∀ D ∈ faults (112*2^t) (6*2^t), P D ⊆ range (112*2^t) \ D)
    (dec : Axis d (joint (112*2^t) (faults (112*2^t) (6*2^t)) P misses)) :
    2*t+14 ≤ d := by
  let n := 112*2^t
  have z := fourteen (t+3) (a:=0) (b:=0) dec (by
    intro x y h
    rw [show 14*2^(t+3) = n by unfold n;rw [pow_add];ring] at h
    let T : Finset ℕ := {x,n-1-y}
    have s : T.card ≤ 2 := by
      apply le_trans (card_insert_le ..)
      simp
    have f : T ∈ faults n (6*2^t) := by
      apply memFault.mpr
      constructor
      · intro i w
        simp [T] at w
        exact mem_range.mpr (by omega)
      · have := Nat.two_pow_pos t
        omega
    have skip (p) (u : p ∈ T) : p∉P T := fun w => (mem_sdiff.mp (wire T f w)).2 u
    simp only [zero_add]
    exact ⟨T,f,Or.inr ⟨h,skip x (by simp [T]),skip (n-1-y) (by simp [T])⟩⟩)
  omega
#print axioms switchClass
#print axioms switching
#print axioms blindSwitch
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
