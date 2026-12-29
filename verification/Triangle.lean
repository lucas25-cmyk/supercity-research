import Forbidden
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 2000000
abbrev Family4 := Finset ℕ → Prop
variable {A B C D : Family4}
structure Eligible (A : Family4) : Prop where
  small : ∀ a, A a → a ⊆ install 1 ∧ a.card ≤ 2
  tree : Axis 13 (regionOf 112 (install 1) A)

def PairsOnly (A : Family4) := ∀ a, A a → a.card = 2
def Apart4 (A B : Family4) := ∀ a, A a → ∀ b, B b → Disjoint a b
def Seven4 (A B C D : Family4) :=
  ∀ a, A a → ∀ b, B b → ∀ c, C c → ∀ d, D d → 7 ≤ (a ∪ b ∪ c ∪ d).card

theorem Eligible.existsSet (h : Eligible A) : ∃ a, A a := by
  by_contra e
  have t : costCover 112 6 13 1 (install 1) := by
    apply (forbiddenCriterion fullHit13).mpr
    exact ⟨fun _ => A,⟨fun _ _ => h.small,fun _ _ =>
      ⟨0,by decide,fun a k => (e ⟨a,k⟩).elim⟩⟩,fun _ _ => h.tree⟩
  have := sizeFour t
  omega

def fourMap (A B C D : Family4) : ℕ → Family4
 | 0 => A
 | 1 => B
 | 2 => C
 | _ => D

theorem fourFamilies : costCover 112 6 13 4 (install 1) ↔
    ∃ A B C D, Eligible A ∧ Eligible B ∧ Eligible C ∧ Eligible D ∧ Seven4 A B C D := by
  rw [forbiddenCriterion fullHit13]
  constructor
  · rintro ⟨M,⟨s,cov⟩,trees⟩
    have g (i) (hi : i < 4) : Eligible (M i) := ⟨s i hi,trees i hi⟩
    refine ⟨M 0,M 1,M 2,M 3,g 0 (by decide),g 1 (by decide),g 2 (by decide),
      g 3 (by decide),?_⟩
    intro a u b v c w d t
    by_contra q
    have sub : a ∪ b ∪ c ∪ d ⊆ install 1 := union_subset (union_subset
      (union_subset (s 0 (by decide) _ u).1 (s 1 (by decide) _ v).1)
        (s 2 (by decide) _ w).1) (s 3 (by decide) _ t).1
    obtain ⟨i,hi,h⟩ := cov _ (mem_filter.mpr ⟨mem_powerset.mpr
      (sub.trans (filter_subset _ _)),by omega⟩)
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact h a u (by intro x hx; simp [hx])
    · exact h b v (by intro x hx; simp [hx])
    · exact h c w (by intro x hx; simp [hx])
    · exact h d t (by intro x hx; simp [hx])
  · rintro ⟨A,B,C,D,h,k,l,m,p⟩
    have g (i) (hi : i < 4) : Eligible (fourMap A B C D i) := by
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact h
      · exact k
      · exact l
      · exact m
    refine ⟨fourMap A B C D,⟨fun i hi => (g i hi).small,?_⟩,fun i hi => (g i hi).tree⟩
    intro F hf
    by_contra z
    have fail (i) (hi : i<4) : ∃ a, fourMap A B C D i a ∧ a ⊆ F := by
      by_contra no
      exact z ⟨i,hi,fun a y v => no ⟨a,y,v⟩⟩
    obtain ⟨a,u,u'⟩ := fail 0 (by decide)
    obtain ⟨b,v,v'⟩ := fail 1 (by decide)
    obtain ⟨c,w,w'⟩ := fail 2 (by decide)
    obtain ⟨d,t,t'⟩ := fail 3 (by decide)
    exact Nat.not_succ_le_self 6 (((p a u b v c w d t).trans
      (card_le_card (union_subset (union_subset (union_subset u' v') w') t'))).trans
      (mem_filter.mp hf).2)

theorem Seven4.ab (p : Seven4 A B C D) : Seven4 B A C D := by
  intro b v a u c w d t
  rw [union_comm b a]
  exact p a u b v c w d t

theorem Seven4.bc (p : Seven4 A B C D) : Seven4 A C B D := by
  intro a u c w b v d t
  rw [union_assoc a c b, union_comm c b, ← union_assoc]
  exact p a u b v c w d t

theorem Seven4.cd (p : Seven4 A B C D) : Seven4 A B D C := by
  intro a u b v d t c w
  rw [union_assoc (a ∪ b) d c, union_comm d c, ← union_assoc (a ∪ b)]
  exact p a u b v c w d t

theorem Apart4.flip (p : Apart4 A B) : Apart4 B A :=
  fun b v a u => (p a u b v).symm

private theorem sepBound {a b : Finset ℕ} (h : a.card+b.card ≤ (a ∪ b).card) :
    Disjoint a b := by
  have := card_union_add_card_inter a b
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem Seven4.force (p : Seven4 A B C D) (l : Eligible C) (m : Eligible D)
    {a b} (h : A a) (k : B b) (sz : (a ∪ b).card ≤ 3) :
    Apart4 C D ∧ PairsOnly C ∧ PairsOnly D := by
  have s (c) (w : C c) (d) (t : D d) :
      Disjoint c d ∧ c.card=2 ∧ d.card=2 := by
    have v := p a h b k c w d t
    rw [union_assoc (a ∪ b)] at v
    have := card_union_le (a ∪ b) (c ∪ d)
    have := card_union_le c d
    have := (l.small c w).2
    have := (m.small d t).2
    exact ⟨sepBound (by omega),by omega,by omega⟩
  obtain ⟨c,w⟩ := l.existsSet
  obtain ⟨d,t⟩ := m.existsSet
  exact ⟨fun i e j f => (s i e j f).1,fun i e => (s i e d t).2.1,
    fun j f => (s c w j f).2.2⟩


/-- Geometric premise. Three eligible pair families cannot have disjoint supports. -/
def NoThree4 := ∀ {X Y Z : Family4}, Eligible X → Eligible Y → Eligible Z →
  PairsOnly X → PairsOnly Y → PairsOnly Z → Apart4 X Y → Apart4 X Z → Apart4 Y Z → False

theorem Seven4.pure (p : Seven4 A B C D) (h : Eligible A) (k : Eligible B)
    (l : Eligible C) (m : Eligible D) (r : NoThree4) : PairsOnly A := by
  intro a u
  by_contra bad
  have short (X : Family4) (e : Eligible X) : ∃ x, X x ∧ (a ∪ x).card ≤ 3 := by
    obtain ⟨x,v⟩ := e.existsSet
    have := (e.small x v).2
    have := (h.small a u).2
    have := card_union_le a x
    exact ⟨x,v,by omega⟩
  obtain ⟨b,v,v'⟩ := short B k
  obtain ⟨c,w,w'⟩ := short C l
  obtain ⟨d,t,t'⟩ := short D m
  obtain ⟨cd,pc,pd⟩ := p.force l m u v v'
  obtain ⟨bd,pb,_⟩ := p.bc.force k m u w w'
  exact r k l m pb pc pd (p.cd.bc.force k l u t t').1 bd cd

theorem Seven4.opposite (p : Seven4 A B C D) (h : Eligible A) (k : Eligible B)
    (l : Eligible C) (m : Eligible D) (meet : ¬ Apart4 A B) : Apart4 C D := by
  by_contra q
  apply meet
  intro a u b v
  apply sepBound
  have := (h.small a u).2
  have := (k.small b v).2
  have : ¬ (a ∪ b).card ≤ 3 := fun sz => q (p.force l m u v sz).1
  omega

/-- A chosen edge may meet at most one of the other two chosen edges.
The three edges must also be distinct. -/
def Local4 (b c d : Finset ℕ) : Prop :=
  b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ((Disjoint b c ∧ Disjoint b d) ∨ (Disjoint b c ∧ Disjoint c d) ∨
     (Disjoint b d ∧ Disjoint c d))

private theorem distinct4 {b c : Finset ℕ} (h : b.card=2) (k : c.card=2)
    (s : b ≠ c) : 3 ≤ (b ∪ c).card := by
  by_contra no
  exact s ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
    (eq_of_subset_of_card_le subset_union_right (by omega)).symm)

theorem localEquiv {b c d : Finset ℕ} (h : b.card=2) (k : c.card=2) (l : d.card=2) :
    5 ≤ (b ∪ c ∪ d).card ↔ Local4 b c d := by
  constructor
  · intro p
    have q := card_union_le (b ∪ c) d
    have t := card_union_le b c
    have q' := card_union_le (b ∪ d) c
    have t' := card_union_le b d
    have q'' := card_union_le b (c ∪ d)
    have t'' := card_union_le c d
    rw [union_assoc b d c,union_comm d c,← union_assoc] at q'
    rw [← union_assoc] at q''
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl
      rw [union_idempotent] at q p
      omega
    · rintro rfl
      rw [union_idempotent] at q'
      omega
    · rintro rfl
      rw [union_idempotent] at q''
      omega
    by_cases a : Disjoint b c
    · by_cases e : Disjoint b d
      · exact Or.inl ⟨a,e⟩
      have g : (b ∪ d).card < 4 := by
        by_contra no
        exact e (sepBound (by omega))
      have r : Disjoint (b ∪ d) c := by
        apply sepBound
        rw [union_assoc b d c,union_comm d c,← union_assoc]
        omega
      exact Or.inr (Or.inl ⟨a,(disjoint_union_left.mp r).2.symm⟩)
    have g : (b ∪ c).card < 4 := by
      by_contra no
      exact a (sepBound (by omega))
    have r : Disjoint (b ∪ c) d := sepBound (by omega)
    exact Or.inr (Or.inr (disjoint_union_left.mp r))
  · rintro ⟨u,v,w,r⟩
    rcases r with ⟨a,e⟩|⟨a,e⟩|⟨a,e⟩
    · rw [union_assoc,card_union_of_disjoint (disjoint_union_right.mpr ⟨a,e⟩)]
      have := distinct4 k l w
      omega
    · rw [union_assoc,union_comm c d,← union_assoc,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨a,e.symm⟩)]
      have := distinct4 h l v
      omega
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨a,e⟩)]
    have := distinct4 h k u
    omega

structure Simple4 (A : Family4) : Prop extends Eligible A where
  pairs : PairsOnly A

def Graphic4 (A B C D : Family4) :=
  Simple4 A ∧ Simple4 B ∧ Simple4 C ∧ Simple4 D ∧
    Apart4 A B ∧ Apart4 A C ∧ Apart4 A D ∧
    ¬ Apart4 B C ∧ ¬ Apart4 B D ∧ ¬ Apart4 C D ∧
    ∀ b, B b → ∀ c, C c → ∀ d, D d → Local4 b c d

theorem Seven4.graph (p : Seven4 A B C D) (h : Simple4 A) (k : Simple4 B)
    (l : Simple4 C) (m : Simple4 D) (ab : Apart4 A B) (ac : Apart4 A C)
    (ad : Apart4 A D) (r : NoThree4) : Graphic4 A B C D := by
  refine ⟨h,k,l,m,ab,ac,ad,
    r h.toEligible k.toEligible l.toEligible h.pairs k.pairs l.pairs ab ac,
    r h.toEligible k.toEligible m.toEligible h.pairs k.pairs m.pairs ab ad,
    r h.toEligible l.toEligible m.toEligible h.pairs l.pairs m.pairs ac ad,?_⟩
  intro b v c w d t
  obtain ⟨a,u⟩ := h.toEligible.existsSet
  apply (localEquiv (k.pairs _ v) (l.pairs _ w) (m.pairs _ t)).mp
  have f := p a u b v c w d t
  rw [union_assoc (a ∪ b),union_assoc a] at f
  have := card_union_le a (b ∪ (c ∪ d))
  have := h.pairs _ u
  rw [union_assoc]
  omega


private theorem isolate4 {a b c d e f : Prop}
    (x : a → b → d → False) (y : a → c → e → False)
    (z : b → c → f → False) (w : d → e → f → False)
    (u : ¬a → f) (v : ¬b → e) (t : ¬c → d) :
    (a ∧ b ∧ c) ∨ (a ∧ d ∧ e) ∨ (b ∧ d ∧ f) ∨ (c ∧ e ∧ f) := by
  classical
  grind only

theorem triangleCriterion (r : NoThree4) :
    costCover 112 6 13 4 (install 1) ↔ ∃ A B C D, Graphic4 A B C D := by
  rw [fourFamilies]
  constructor
  · rintro ⟨A,B,C,D,h,k,l,m,p⟩
    have a : Simple4 A := ⟨h,p.pure h k l m r⟩
    have b : Simple4 B := ⟨k,p.ab.pure k h l m r⟩
    have c : Simple4 C := ⟨l,p.bc.ab.pure l h k m r⟩
    have d : Simple4 D := ⟨m,p.cd.bc.ab.pure m h k l r⟩
    have t := isolate4 (r h k l a.pairs b.pairs c.pairs) (r h k m a.pairs b.pairs d.pairs)
      (r h l m a.pairs c.pairs d.pairs) (r k l m b.pairs c.pairs d.pairs)
      (p.opposite h k l m) (p.bc.opposite h l k m) (p.cd.bc.opposite h m k l)
    rcases t with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
    · exact ⟨A,B,C,D,p.graph a b c d u v w r⟩
    · exact ⟨B,A,C,D,p.ab.graph b a c d u.flip v w r⟩
    · exact ⟨C,A,B,D,p.bc.ab.graph c a b d u.flip v.flip w r⟩
    exact ⟨D,A,B,C,p.cd.bc.ab.graph d a b c u.flip v.flip w.flip r⟩
  · rintro ⟨A,B,C,D,h,k,l,m,ab,ac,ad,_,_,_,t⟩
    refine ⟨A,B,C,D,h.toEligible,k.toEligible,l.toEligible,m.toEligible,?_⟩
    intro a u b v c w d e
    have good := (localEquiv (k.pairs b v) (l.pairs c w) (m.pairs d e)).mpr
      (t b v c w d e)
    have iso : Disjoint a (b ∪ c ∪ d) := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨ab a u b v,ac a u c w⟩,ad a u d e⟩
    rw [union_assoc a b c,union_assoc a (b ∪ c) d,card_union_of_disjoint iso,h.pairs a u]
    omega


/-- Zero-based indices within the suffix 81 through 112. -/
noncomputable def supportRight (n : ℕ) (A : Family4) : Finset ℕ := by
  classical
  exact (range n).filter fun i => ∃ a, A a ∧ 80+i ∈ a

theorem supportBounds {n : ℕ} (ab : Apart4 A B) :
    Disjoint (supportRight n A) (supportRight n B) := by
  classical
  apply disjoint_left.mpr
  intro i a b
  obtain ⟨_,s,u,v⟩ := mem_filter.mp a
  obtain ⟨_,t,x,y⟩ := mem_filter.mp b
  exact disjoint_left.mp (ab s u t x) v y

private theorem tripleBound (n : ℕ) (ab : Apart4 A B) (ac : Apart4 A C)
    (bc : Apart4 B C) :
    (supportRight n A).card + (supportRight n B).card + (supportRight n C).card ≤ n := by
  classical
  have sub (X : Family4) : supportRight n X ⊆ range n := filter_subset _ _
  have u := card_le_card (union_subset (union_subset (sub A) (sub B)) (sub C))
  rw [card_range,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨supportBounds ac,supportBounds bc⟩),card_union_of_disjoint (supportBounds ab)] at u
  exact u

/-- Only the numerical table from the thirteen-cut calculation is external. -/
def RightTable4 := ∀ X : Family4, Eligible X → PairsOnly X →
  let j := (supportRight 32 X).card
  let k := (supportRight 25 X).card
  10 ≤ j ∧ (j ≤ 10 → 10 ≤ k) ∧ (j ≤ 11 → 9 ≤ k) ∧ (j ≤ 12 → 6 ≤ k)

theorem tableNoThree (table : RightTable4) : NoThree4 := by
  intro X Y Z x y z i j k xy xz yz
  have u := tripleBound 32 xy xz yz
  have v := tripleBound 25 xy xz yz
  have a := table X x i
  have b := table Y y j
  have c := table Z z k
  dsimp only at a b c
  omega

theorem triangleFromTable (table : RightTable4) :
    costCover 112 6 13 4 (install 1) ↔ ∃ A B C D, Graphic4 A B C D :=
  triangleCriterion (tableNoThree table)


def Expanded4 (S : Finset ℕ) (a : Finset ℕ) :=
  a.card = 2 ∧ ∀ i ∈ a, i < 9 ∨ (80 ≤ i ∧ i-80 ∈ S)

/-- The external circuit is needed for complete graphs only. -/
def CliqueTable4 := ∀ S : Finset ℕ, S ⊆ range 32 →
  Axis 13 (regionOf 112 (install 1) (Expanded4 S)) →
  let j := S.card
  let k := (S ∩ range 25).card
  10 ≤ j ∧ (j ≤ 10 → 10 ≤ k) ∧ (j ≤ 11 → 9 ≤ k) ∧ (j ≤ 12 → 6 ≤ k)

theorem cliqueToTable (t : CliqueTable4) : RightTable4 := by
  classical
  intro X g p
  have extn (a) (h : X a) : Expanded4 (supportRight 32 X) a := by
    refine ⟨p a h,?_⟩
    intro i hi
    obtain ⟨b,c⟩ := mem_filter.mp ((g.small _ h).1 hi)
    have := mem_range.mp b
    rcases c with l|r
    · exact Or.inl l
    refine Or.inr ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),a,h,?_⟩⟩
    rwa [Nat.add_sub_of_le r]
  have axis : Axis 13 (regionOf 112 (install 1) (Expanded4 (supportRight 32 X))) := by
    apply restrictAxis g.tree
    exact fun _ _ h => ⟨h.1,fun a ha => h.2 a (extn a ha)⟩
  have eq : supportRight 25 X = supportRight 32 X ∩ range 25 := by
    ext i
    simp only [supportRight,mem_filter,mem_range,mem_inter]
    constructor
    · exact fun h => ⟨⟨by omega,h.2⟩,h.1⟩
    exact fun h => ⟨h.2,h.1.2⟩
  rw [eq]
  exact t (supportRight 32 X) (filter_subset ..) axis

theorem triangleFromCliques (t : CliqueTable4) :
    costCover 112 6 13 4 (install 1) ↔ ∃ A B C D, Graphic4 A B C D :=
  triangleFromTable (cliqueToTable t)

def IsClique4 (B : Family4) := ∀ b, B b → ∀ e, B e →
  ∀ x ∈ b, ∀ y ∈ e, x ≠ y → B {x,y}

private theorem witness4 (meet : ¬ Apart4 B C) :
    ∃ b c, B b ∧ C c ∧ ∃ x, x ∈ b ∧ x ∈ c := by
  by_contra no
  apply meet
  exact fun b hb c hc => disjoint_left.mpr fun x u v => no ⟨b,c,hb,hc,x,u,v⟩

/-- Even a single triangle colour cannot contain all its support pairs. -/
theorem nonClique4 (g : Graphic4 A B C D) : ¬ IsClique4 B := by
  rintro cl
  obtain ⟨_,_,_,_,_,_,_,bc,bd,_,t⟩ := g
  obtain ⟨b,c,h,k,x,u,v⟩ := witness4 bc
  obtain ⟨e,d,s,l,y,w,z⟩ := witness4 bd
  have impossible (a) (ha : B a) (m : x ∈ a) (n : y ∈ a) : False := by
    have r := (t a ha c k d l).2.2.2
    have i : ¬ Disjoint a c := fun p => disjoint_left.mp p m v
    have j : ¬ Disjoint a d := fun p => disjoint_left.mp p n z
    tauto
  by_cases eq : x=y
  · exact impossible b h u (eq ▸ u)
  exact impossible _ (cl b h e s x u y w eq) (by simp) (by simp)

#print axioms fourFamilies
#print axioms localEquiv
#print axioms triangleCriterion
#print axioms tableNoThree
#print axioms triangleFromTable
#print axioms cliqueToTable
#print axioms triangleFromCliques
#print axioms nonClique4
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice

