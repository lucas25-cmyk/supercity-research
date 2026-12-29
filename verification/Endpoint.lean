import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring.Basic
-- Isolated proof for the interval model. The shape lemma specializes the two test families.
namespace Audit.PathPeriod.Profile.Windows.Threshold
def inside (v u x:ℕ):Prop:=if v≤u then v≤x ∧ x≤u else x≥v ∨ x≤u
def active (a L k B v u:ℕ):Prop:=
  1≤v ∧ v≤a ∧ 1≤u ∧ u≤a ∧
  (if v≤u ∧ u<a then L≥2 ∨ (L=1 ∧ v≤k) else L≥1 ∨ v≤k) ∧
  L+(if v<k then 1 else 0)+(if u<v then 1 else 0)≤B

def family (a L k B:ℕ) (v u:ℕ):Prop:=active a L k B v u ∧ v≠u+1
def detects (a v u:ℕ) (X:ℕ→Prop):Prop:=∃x,1≤x ∧ x≤a ∧ X x ∧ inside v u x
def matchOn (a:ℕ) (F:ℕ→ℕ→Prop) (X Y:ℕ→Prop):Prop:=
  ∀v u,F v u → (detects a v u X ↔ detects a v u Y)

end Audit.PathPeriod.Profile.Windows.Threshold

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 1800000
abbrev Region:=ℕ→ℕ→Prop
def Unique (A:Region):Prop:=∀x y u v,A x y→A u v→x=u ∧ y=v
-- Single-ended probes only. We even allow out-of-range thresholds.
inductive Axis:ℕ→Region→Prop where
 | leaf {d A} (h:Unique A):Axis d A
 | row {d A} (k:ℕ) (l:Axis d fun x y=>A x y ∧ x<k)
                    (r:Axis d fun x y=>A x y ∧ k≤x):Axis (d+1) A
 | col {d A} (k:ℕ) (l:Axis d fun x y=>A x y ∧ y<k)
                    (r:Axis d fun x y=>A x y ∧ k≤y):Axis (d+1) A
def side:ℕ→ℕ
 | 0=>0
 | i+1=>2^i
def corner (i j x y:ℕ):Prop:=
 x≤side i ∧ y≤side j ∧ (i=0 ∨ j=0 ∨ x<side i ∨ y<side j)
def Has (A:Region) (i j a b:ℕ):Prop:=∀x y,corner i j x y→A (a+x) (b+y)
theorem cornerSwap (i j x y:ℕ):corner i j x y↔corner j i y x:=by unfold corner;omega
def swap (A:Region):Region:=fun x y=>A y x
theorem Has.swap {A:Region} {i j a b:ℕ} (h:Has A i j a b):Has (Depth.swap A) j i b a:=
  fun x y e=>h y x ((cornerSwap _ _ _ _).mp e)
theorem sidePos (i:ℕ):0<side (i+1):=by rw [side];positivity
theorem fork {A:Region} {i j a b:ℕ} (h:Has A (i+1) j a b) (k:ℕ):
 (∃u,Has (fun x y=>A x y ∧ x<k) i j u b) ∨ (∃u,Has (fun x y=>A x y ∧ k≤x) i j u b):=by
  have g:=sidePos i
  have e:side i<side (i+1) ∧ side i+side i≤side (i+1):=by
    cases i with
    | zero=>decide
    | succ t=>simp only [side,pow_succ] at *;omega
  by_cases w:a+side i<k
  · left;refine ⟨a,?_⟩
    intro x y d
    unfold corner at d
    exact ⟨h x y ⟨by omega,d.2.1,Or.inr (Or.inr (Or.inl (by omega)))⟩,by omega⟩
  right
  by_cases q:i=0
  · subst i
    refine ⟨a,?_⟩
    intro x y d
    simp only [corner,side] at d w
    exact ⟨h x y ⟨by simp [side];omega,d.2.1,Or.inr (Or.inr (Or.inl (by omega)))⟩,by omega⟩
  refine ⟨a+side i,?_⟩
  intro x y d
  unfold corner at d
  rw [Nat.add_assoc]
  exact ⟨h _ _ (by unfold corner;omega),by omega⟩
theorem lower {d:ℕ} {A:Region} (t:Axis d A) (i j a b:ℕ) (h:Has A i j a b):i+j≤d:=by
  induction t generalizing i j a b with
  | leaf p=>
    have r:=h 0 0 (by unfold corner;cases i <;>cases j <;>simp [side])
    cases i with
    | succ i=>
      have v:=sidePos i
      have u:=h 1 0 (by unfold corner;cases j with
                        | zero=>omega
                        | succ j=>have:=sidePos j;omega)
      have:=p _ _ _ _ r u;omega
    | zero=>
      cases j with
      | zero=>omega
      | succ j=>
        have v:=sidePos j
        have u:=h 0 1 (by unfold corner;omega)
        have:=p _ _ _ _ r u;omega
  | row k _ _ L R=>
    cases i with
    | zero=>
      by_cases e:a<k
      · have:=L 0 j a b (by intro x y w;have hx:=w.1;rw [side] at hx;exact ⟨h _ _ w,by omega⟩);omega
      have:=R 0 j a b (by intro x y w;exact ⟨h _ _ w,by omega⟩);omega
    | succ i=>
      rcases fork h k with ⟨u,w⟩|⟨u,w⟩
      · have:=L i j u b w;omega
      have:=R i j u b w;omega
  | col k _ _ L R=>
    cases j with
    | zero=>
      by_cases e:b<k
      · have:=L i 0 a b (by intro x y w;have hy:=w.2.1;rw [side] at hy;exact ⟨h _ _ w,by omega⟩);omega
      have:=R i 0 a b (by intro x y w;exact ⟨h _ _ w,by omega⟩);omega
    | succ j=>
      rcases fork h.swap k with ⟨u,w⟩|⟨u,w⟩
      · have:=L i j a u w.swap;omega
      have:=R i j a u w.swap;omega
#print axioms lower
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 1600000
def Tri (A:Region) (n a b:ℕ):Prop:=∀x y,x+y<n→A (a+x) (b+y)
theorem base {d:ℕ} {A:Region} (t:Axis d A) (i j a b:ℕ)
   (h:Tri A (2^i+2^j) a b):i+j+2≤d:=by
  have f:Has A (i+1) (j+1) a b:=by
    intro x y w
    simp only [corner,side] at w
    exact h x y (by omega)
  have:=lower t _ _ _ _ f
  omega
def Limit (n c:ℕ):Prop:=∀ ⦃A d a b⦄,Axis d A→Tri A n a b→c≤d
theorem widen {m c:ℕ} (d:Limit m c) (i j:ℕ)
    (h : c ≤ i + j + 2) (z : 2^j ≤ m) (positive:0<m):Limit (2^i+m) (c+1):=by
  intro A depth a b t f
  have p:0<2^i:=by positivity
  cases t with
  | leaf u=>
    have:=u _ _ _ _ (f 0 0 (by omega)) (f 1 0 (by omega));omega
  | row k L R=>
    by_cases q:a+2^i<k
    · have g:=lower L (i+1) (j+1) a b (by
        intro x y e
        simp only [corner,side] at e
        exact ⟨f _ _ (by omega),by omega⟩)
      omega
    have g:=d (a:=a+2^i) (b:=b) R (by
      intro x y e
      rw [Nat.add_assoc]
      exact ⟨f _ _ (by omega),by omega⟩)
    omega
  | col k L R=>
    by_cases q:b+2^i<k
    · have g:=lower L (j+1) (i+1) a b (by
        intro x y e
        simp only [corner,side] at e
        exact ⟨f _ _ (by omega),by omega⟩)
      omega
    have g:=d (a:=a) (b:=b+2^i) R (by
      intro x y e
      rw [Nat.add_assoc]
      exact ⟨f _ _ (by omega),by omega⟩)
    omega
theorem fourteen (t:ℕ):Limit (14*2^t) (2*t+8):=by
  have p:0<2^t:=by positivity
  have h:Limit (8*2^t) (2*t+6):=by
    intro A d a b y f
    have e:2^(t+2)+2^(t+2)=8*2^t:=by rw [pow_add];ring
    have g:=base y (t+2) (t+2) a b (by rw [e];exact f)
    omega
  have v:=widen h (t+1) (t+3) (by omega) (by rw [pow_add];norm_num;omega) (by omega)
  rw [show 2^(t+1)+8*2^t=10*2^t by rw [pow_add];ring] at v
  have w:=widen v (t+2) (t+3) (by omega) (by rw [pow_add];norm_num;omega) (by omega)
  rw [show 2^(t+2)+10*2^t=14*2^t by rw [pow_add];ring] at w
  exact w
#print axioms fourteen
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 2000000
def worlds (n:ℕ):Region:=fun x y=>x+y<n ∨ (x=n ∧ y=n)
def legal (wide:Bool) (n p q:ℕ):Prop:=p=0 ∨ q=0 ∨ (wide=true ∧ p+q≤n)
-- Out-of-range one-ended questions are constants and can be contracted.
inductive Plan (wide:Bool) (n:ℕ):ℕ→Region→Prop where
 | leaf {d A} (h:Unique A):Plan wide n d A
 | cut {d A} (p q:ℕ) (ok:legal wide n p q)
   (l:Plan wide n d fun x y=>A x y ∧ (x<p ∨ y<q))
   (r:Plan wide n d fun x y=>A x y ∧ p≤x ∧ q≤y):Plan wide n (d+1) A
variable {wide:Bool} {n d:ℕ} {A:Region}
theorem axis (t:Plan false n d A):Axis d A:=by
  induction t with
  | leaf h=>exact .leaf h
  | cut p q h _ _ L R=>
    simp [legal] at h
    rcases h with h|h
    · subst p
      simp only [Nat.not_lt_zero,false_or,Nat.zero_le,true_and] at L R
      exact .col _ L R
    subst q
    simp only [Nat.not_lt_zero,or_false,Nat.zero_le,and_true] at L R
    exact .row _ L R
theorem info (t:Plan wide n d A) (s:Finset (ℕ×ℕ)) (h:∀z∈s,A z.1 z.2):s.card≤2^d:=by
  induction t generalizing s with
  | leaf w=>
    have l:s.card≤1:=by
      rw [Finset.card_le_one]
      intro a ha b hb
      have v:=w _ _ _ _ (h _ ha) (h _ hb)
      exact Prod.ext v.1 v.2
    exact l.trans (Nat.one_le_pow _ _ (by decide))
  | cut p q _ _ _ L R=>
    let f:=fun z:ℕ×ℕ=>z.1<p ∨ z.2<q
    have v:=L (s.filter f) (by
      intro z h'
      obtain ⟨hz,e⟩:=mem_filter.mp h'
      exact ⟨h _ hz,e⟩)
    have w:=R (s.filter fun z=>¬f z) (by
      intro z h'
      obtain ⟨hz,e⟩:=mem_filter.mp h'
      unfold f at e
      exact ⟨h _ hz,by omega⟩)
    rw [←s.filter_card_add_filter_neg_card_eq_card f,pow_succ,mul_two]
    exact Nat.add_le_add v w
theorem box (wide:Bool) (n i j:ℕ) (A:Region) (a b:ℕ)
    (h:∀x y,A x y→a≤x ∧ x<a+2^i ∧ b≤y ∧ y<b+2^j):Plan wide n (i+j) A:=by
  induction i generalizing A a with
  | zero=>
    rw [zero_add]
    induction j generalizing A b with
    | zero=>
      apply Plan.leaf
      intro x y u v s f
      have l:=h _ _ s
      have r:=h _ _ f
      simp only [pow_zero] at l r;omega
    | succ j ih=>
      apply Plan.cut 0 (b+2^j) (Or.inl rfl)
      · apply ih (b:=b)
        intro x y z
        have g:=h _ _ z.1;omega
      apply ih (b:=b+2^j)
      intro x y z
      have g:=h _ _ z.1;rw [pow_succ] at g;omega
  | succ i ih=>
    rw [Nat.succ_add]
    apply Plan.cut (a+2^i) 0 (Or.inr (Or.inl rfl))
    · apply ih (a:=a)
      intro x y z
      have g:=h _ _ z.1;omega
    apply ih (a:=a+2^i)
    intro x y z
    have g:=h _ _ z.1;rw [pow_succ] at g;omega
theorem coarse (t:ℕ): Plan false (14*2^t) (2*t+8) (worlds (14*2^t)):=by
  rw [show 2*t+8=(t+4)+(t+4) by omega]
  apply box _ _ _ _ _ 0 0
  intro x y h
  have v:0<2^t:=by positivity
  unfold worlds at h
  rw [pow_add];norm_num;omega
#print axioms coarse
#print axioms axis
#print axioms info
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 1800000
def pts (n:ℕ):Finset (ℕ×ℕ):=(range n).biUnion fun i=>
  (range (i+1)).image fun j=>(j,i-j)
theorem cardPts (n:ℕ):2*(pts n).card=n*(n+1):=by
  unfold pts
  rw [Finset.card_biUnion]
  · have f (i:ℕ):((range (i+1)).image fun j=>(j,i-j)).card=i+1:=by
      rw [card_image_of_injective _ (by intro a b h;exact congrArg Prod.fst h),card_range]
    simp only [f]
    induction n with
    | zero=>simp
    | succ n h=>rw [sum_range_succ,mul_add,h];ring
  intro i _ j _ h
  simp only [Function.onFun,Finset.disjoint_left,mem_image,mem_range]
  rintro v ⟨a,b,rfl⟩ ⟨x,e,f⟩
  simp only [Prod.mk.injEq] at f
  omega
theorem inPts {n:ℕ} (z:ℕ×ℕ) (e:z∈pts n):worlds n z.1 z.2:=by
  obtain ⟨i,l,r⟩:=mem_biUnion.mp e
  obtain ⟨j,h,rfl⟩:=mem_image.mp r
  rw [mem_range] at l h
  exact Or.inl (show j+(i-j)<n by omega)
theorem entropy (t d:ℕ) {wide:Bool} (s:Plan wide (14*2^t) d (worlds (14*2^t))):
    2*t+7≤d:=by
  have e:=info s (pts _) inPts
  by_contra! lt
  have v:=e.trans (Nat.pow_le_pow_right (by decide : 0<2) (show d≤t+t+6 by omega))
  rw [pow_add,pow_add] at v
  have u:0<2^t:=by positivity
  have h:=Nat.mul_le_mul_left 2 v
  rw [cardPts] at h
  nlinarith [Nat.mul_pos u u]
#print axioms entropy
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 4500000
def budget (w:Bool):ℕ:=if w then 2 else 1
def asks (n v u x y:ℕ):Prop:=
 x+y<n ∧ (inside v u (x+1) ∨ inside v u (n-y))
variable {n v u p q d:ℕ} {w:Bool}
theorem shape (h:family n 1 1 (budget w) v u):
    1≤v ∧ v≤n ∧ 1≤u ∧ u≤n ∧ (v=1 ∨ u=n ∨ (w=true ∧ u+1<v)):=by
  unfold family active budget at h
  split_ifs at h <;> grind
theorem back {n v u:ℕ} (h:1≤v ∧ v≤n ∧ 1≤u ∧ u≤n ∧ (v=1 ∨ u=n ∨ (w=true ∧ u+1<v))):
    family n 1 1 (budget w) v u:=by
  unfold family active budget
  split_ifs <;> grind
theorem frontProbe (k:ℕ) (e:0<k) (b:k≤n):
   family n 1 1 (budget w) 1 k ∧ ∀x y,worlds n x y→(asks n 1 k x y ↔ x<k):=by
  refine ⟨back (by omega),?_⟩
  intro x y c
  unfold worlds at c
  unfold asks inside;split_ifs <;>omega
theorem rearProbe (k:ℕ) (e:0<k) (b:k≤n):
   family n 1 1 (budget w) (n+1-k) n ∧ ∀x y,worlds n x y→(asks n (n+1-k) n x y ↔ y<k):=by
  refine ⟨back (by omega),?_⟩
  intro x y c
  unfold worlds at c
  unfold asks inside;split_ifs <;>omega
theorem encode (h:family n 1 1 (budget w) v u):
    ∃p q,legal w n p q ∧ ∀x y,worlds n x y→(asks n v u x y ↔ x<p ∨ y<q):=by
  obtain ⟨a,b,c,e,z⟩:=shape h
  rcases z with k|k|⟨r,k⟩
  · subst v
    refine ⟨u,0,Or.inr (Or.inl rfl),?_⟩
    simpa using (frontProbe (w:=w) u c e).2
  · subst u
    refine ⟨0,n+1-v,Or.inl rfl,?_⟩
    simpa [show n+1-(n+1-v)=v by omega] using (rearProbe (w:=w) (n+1-v) (by omega) (by omega : n+1-v≤n)).2
  refine ⟨u,n+1-v,Or.inr (Or.inr ⟨r,by omega⟩),?_⟩
  intro x y g
  unfold worlds at g
  unfold asks inside;split_ifs <;>omega
theorem decode (h:legal w n p q) (t:0<p+q) (b:p≤n) (a:q≤n):
    ∃v u,family n 1 1 (budget w) v u ∧ ∀x y,worlds n x y→(asks n v u x y ↔ x<p ∨ y<q):=by
  by_cases g:p=0
  · subst p;exact ⟨n+1-q,n,(rearProbe q (by omega) a).1,by simpa using (rearProbe (w:=w) q (by omega) a).2⟩
  by_cases f:q=0
  · subst q;exact ⟨1,p,(frontProbe p (by omega) b).1,by simpa using (frontProbe (w:=w) p (by omega) b).2⟩
  obtain ⟨r,i⟩:=h.resolve_left g |>.resolve_left f
  by_cases k:p+q=n
  · refine ⟨1,n,(frontProbe n (by omega) le_rfl).1,?_⟩
    intro x y c
    rw [(frontProbe (w:=w) n (by omega) le_rfl).2 x y c]
    unfold worlds at c;omega
  refine ⟨n+1-q,p,back ⟨by omega,by omega,by omega,b,Or.inr (Or.inr ⟨r,by omega⟩)⟩,?_⟩
  intro x y c
  unfold worlds at c
  unfold asks inside;split_ifs <;>omega
#print axioms encode
#print axioms decode
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 2000000
-- Distinguish the empty summary and the possible extreme pairs with actual interval tests.
inductive Suite (w:Bool) (n:ℕ):ℕ→Region→Prop where
 | leaf {d A} (h:Unique A):Suite w n d A
 | waste {d A} (t:Suite w n d A):Suite w n (d+1) A
 | ask {d A} (v u:ℕ) (ok:family n 1 1 (budget w) v u)
   (yes:Suite w n d fun x y=>A x y ∧ asks n v u x y)
   (no:Suite w n d fun x y=>A x y ∧ ¬asks n v u x y):Suite w n (d+1) A
variable {A B:Region} {n d:ℕ} {w:Bool}
theorem toPlan (s:Suite w n d A) (e:∀x y,B x y→A x y ∧ worlds n x y):Plan w n d B:=by
  induction s generalizing B with
  | leaf h=>exact .leaf fun x y u v f g=>h _ _ _ _ (e _ _ f).1 (e _ _ g).1
  | waste _ ih=>
    apply Plan.cut 0 0 (Or.inl rfl)
    · apply Plan.leaf
      intro x y u v g _;omega
    apply ih
    exact fun x y r=>e _ _ r.1
  | ask v u ok _ _ L R=>
    obtain ⟨p,q,h,c⟩:=encode ok
    apply Plan.cut p q h
    · apply L
      intro x y g
      have f:=e _ _ g.1
      exact ⟨⟨f.1,(c x y f.2).mpr g.2⟩,f.2⟩
    apply R
    intro x y g
    have f:=e _ _ g.1
    exact ⟨⟨f.1,by rw [c x y f.2];omega⟩,f.2⟩
theorem toSuite (s:Plan w n d A) (e:∀x y,B x y→A x y ∧ worlds n x y):Suite w n d B:=by
  induction s generalizing B with
  | leaf h=>exact .leaf fun x y u v f g=>h _ _ _ _ (e _ _ f).1 (e _ _ g).1
  | cut p q ok _ _ L R=>
    by_cases v:p+q=0
    · apply Suite.waste;apply R
      intro x y g
      exact ⟨⟨(e _ _ g).1,by omega⟩,(e _ _ g).2⟩
    by_cases b:n<p ∨ n<q
    · apply Suite.waste;apply L
      intro x y g
      obtain ⟨a,c⟩:=e _ _ g
      exact ⟨⟨a,by unfold worlds at c;omega⟩,c⟩
    obtain ⟨i,j,h,c⟩:=decode ok (by omega) (by omega) (by omega)
    apply Suite.ask i j h
    · apply L
      intro x y g
      have f:=e _ _ g.1
      exact ⟨⟨f.1,(c x y f.2).mp g.2⟩,f.2⟩
    apply R
    intro x y g
    have f:=e _ _ g.1
    have r:=g.2
    rw [c x y f.2] at r
    exact ⟨⟨f.1,by omega⟩,f.2⟩
theorem equivalent:Suite w n d (worlds n) ↔ Plan w n d (worlds n):=
  ⟨fun s=>toPlan s (fun _ _ h=>⟨h,h⟩),fun s=>toSuite s (fun _ _ h=>⟨h,h⟩)⟩
#print axioms equivalent
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 3200000
def represents (n:ℕ) (X:ℕ→Prop) (x y:ℕ):Prop:=worlds n x y ∧
  ∀w v u,family n 1 1 (budget w) v u→(detects n v u X ↔ asks n v u x y)
theorem summary (n:ℕ) (X:ℕ→Prop):∃x y,represents n X x y:=by
  classical
  let S:Finset ℕ:=(Icc 1 n).filter X
  have mem (z:ℕ):z∈S↔1≤z ∧ z≤n ∧ X z:=by simp [S,and_assoc]
  by_cases g:S.Nonempty
  · let a:=S.min' g
    let b:=S.max' g
    have m:a∈S:=min'_mem S g
    have h:b∈S:=max'_mem S g
    obtain ⟨j,k,e⟩:=(mem a).mp m
    obtain ⟨p,q,f⟩:=(mem b).mp h
    have d:a≤b:=min'_le S b h
    have s:a-1+(n-b)<n:=by omega
    refine ⟨a-1,n-b,Or.inl s,?_⟩
    intro w v u l
    rw [asks,show a-1+1=a by omega,show n-(n-b)=b by omega]
    constructor
    · rintro ⟨r,h₁,h₂,h₃,i⟩
      have z:=(mem r).mpr ⟨h₁,h₂,h₃⟩
      have i₁:a≤r:=min'_le S r z
      have i₂:r≤b:=le_max' S r z
      obtain ⟨_,_,_,_,g'⟩:=shape l
      refine ⟨s,?_⟩
      unfold inside at *
      split_ifs at * <;>omega
    rintro ⟨_,y|y⟩
    · exact ⟨a,j,k,e,y⟩
    exact ⟨b,p,q,f,y⟩
  refine ⟨n,n,Or.inr ⟨rfl,rfl⟩,?_⟩
  intro w v u _
  constructor
  · rintro ⟨r,a,b,c,_⟩
    exact (g ⟨r,(mem r).mpr ⟨a,b,c⟩⟩).elim
  intro e
  have:=e.1;omega
theorem realize {n x y:ℕ} (e:worlds n x y):∃X,represents n X x y:=by
  refine ⟨fun r=>x+y<n ∧ (r=x+1 ∨ r=n-y),e,?_⟩
  intro w v u _
  unfold detects asks
  constructor
  · rintro ⟨r,_,_,⟨h,h'|h'⟩,t⟩
    · subst r;exact ⟨h,Or.inl t⟩
    subst r;exact ⟨h,Or.inr t⟩
  rintro ⟨t,h|h⟩
  · exact ⟨x+1,by omega,by omega,⟨t,Or.inl rfl⟩,h⟩
  exact ⟨n-y,by omega,by omega,⟨t,Or.inr rfl⟩,h⟩
theorem separate {n x y r s:ℕ} (e:worlds n x y) (g:worlds n r s) (w:Bool)
    (h:∀v u,family n 1 1 (budget w) v u→(asks n v u x y↔asks n v u r s)):x=r ∧ y=s:=by
  have l (k:ℕ) (a:0<k) (b:k≤n):x<k↔r<k:=by
    obtain ⟨v,z⟩:=frontProbe (w:=w) k a b
    rw [←z _ _ e,←z _ _ g,h _ _ v]
  have p (k:ℕ) (a:0<k) (b:k≤n):y<k↔s<k:=by
    obtain ⟨v,z⟩:=rearProbe (w:=w) k a b
    rw [←z _ _ e,←z _ _ g,h _ _ v]
  unfold worlds at e g
  constructor
  · by_contra! u
    rcases lt_or_gt_of_ne u with b|b
    · have:=l r (by omega) (by omega);omega
    have:=l x (by omega) (by omega);omega
  by_contra! u
  rcases lt_or_gt_of_ne u with b|b
  · have:=p s (by omega) (by omega);omega
  have:=p y (by omega) (by omega);omega
#print axioms summary
#print axioms realize
#print axioms separate
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 3000000
theorem hitSide (t:ℕ): Plan false (14*2^t) (2*t+6) (fun x y=>worlds (14*2^t) x y ∧ (x<2^t ∨ y<4*2^t)):=by
  apply Plan.cut (5*2^t) (0*2^t) (Or.inr (Or.inl (by simp)))
  · apply Plan.cut (1*2^t) (0*2^t) (Or.inr (Or.inl (by simp)))
    · rw [show 2*t+4=(t+0)+(t+4) by omega]
      apply box _ _ _ _ _ (0*2^t) (0*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · rw [show 2*t+4=(t+2)+(t+2) by omega]
      apply box _ _ _ _ _ (1*2^t) (0*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
  · apply Plan.cut (9*2^t) (0*2^t) (Or.inr (Or.inl (by simp)))
    · rw [show 2*t+4=(t+2)+(t+2) by omega]
      apply box _ _ _ _ _ (5*2^t) (0*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · apply Plan.cut (11*2^t) (0*2^t) (Or.inr (Or.inl (by simp)))
      · rw [show 2*t+3=(t+1)+(t+2) by omega]
        apply box _ _ _ _ _ (9*2^t) (0*2^t)
        intro x y h
        have v:0<2^t:=by positivity
        unfold worlds at h
        simp only [pow_add];norm_num;omega
      · apply Plan.cut (12*2^t) (0*2^t) (Or.inr (Or.inl (by simp)))
        · rw [show 2*t+2=(t+0)+(t+2) by omega]
          apply box _ _ _ _ _ (11*2^t) (0*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
        · rw [show 2*t+2=(t+1)+(t+1) by omega]
          apply box _ _ _ _ _ (12*2^t) (0*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
theorem missSide (t:ℕ): Plan false (14*2^t) (2*t+6) (fun x y=>worlds (14*2^t) x y ∧ (2^t≤x ∧ 4*2^t≤y)):=by
  apply Plan.cut (0*2^t) (7*2^t) (Or.inl (by simp))
  · apply Plan.cut (0*2^t) (5*2^t) (Or.inl (by simp))
    · rw [show 2*t+4=(t+4)+(t+0) by omega]
      apply box _ _ _ _ _ (1*2^t) (4*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · apply Plan.cut (0*2^t) (6*2^t) (Or.inl (by simp))
      · rw [show 2*t+3=(t+3)+(t+0) by omega]
        apply box _ _ _ _ _ (1*2^t) (5*2^t)
        intro x y h
        have v:0<2^t:=by positivity
        unfold worlds at h
        simp only [pow_add];norm_num;omega
      · rw [show 2*t+3=(t+3)+(t+0) by omega]
        apply box _ _ _ _ _ (1*2^t) (6*2^t)
        intro x y h
        have v:0<2^t:=by positivity
        unfold worlds at h
        simp only [pow_add];norm_num;omega
  · apply Plan.cut (0*2^t) (9*2^t) (Or.inl (by simp))
    · rw [show 2*t+4=(t+3)+(t+1) by omega]
      apply box _ _ _ _ _ (1*2^t) (7*2^t)
      intro x y h
      have v:0<2^t:=by positivity
      unfold worlds at h
      simp only [pow_add];norm_num;omega
    · apply Plan.cut (0*2^t) (11*2^t) (Or.inl (by simp))
      · rw [show 2*t+3=(t+2)+(t+1) by omega]
        apply box _ _ _ _ _ (1*2^t) (9*2^t)
        intro x y h
        have v:0<2^t:=by positivity
        unfold worlds at h
        simp only [pow_add];norm_num;omega
      · apply Plan.cut (0*2^t) (13*2^t) (Or.inl (by simp))
        · rw [show 2*t+2=(t+1)+(t+1) by omega]
          apply box _ _ _ _ _ (1*2^t) (11*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega
        · rw [show 2*t+2=(t+1)+(t+1) by omega]
          apply box _ _ _ _ _ (14*2^t) (14*2^t)
          intro x y h
          have v:0<2^t:=by positivity
          unfold worlds at h
          simp only [pow_add];norm_num;omega


theorem wrapped (t:ℕ):Plan true (14*2^t) (2*t+7) (worlds (14*2^t)):=by
  have promote {A:Region} {n d:ℕ} (h:Plan false n d A):Plan true n d A:=by
    induction h with
    | leaf a=>exact .leaf a
    | cut p q g _ _ L R=>
      apply Plan.cut p q _ L R
      simp [legal] at g ⊢
      omega
  apply Plan.cut (2^t) (4*2^t) (Or.inr (Or.inr ⟨rfl,by omega⟩))
  · exact promote (hitSide t)
  exact promote (missSide t)
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 1400000
def Exact (w:Bool) (n d:ℕ):Prop:=
 Suite w n d (worlds n) ∧ ∀k,Suite w n k (worlds n)→d≤k
theorem budgetGap (t:ℕ):
   Exact false (14*2^t) (2*t+8) ∧ Exact true (14*2^t) (2*t+7):=by
  refine ⟨⟨equivalent.mpr (coarse t),?_⟩,⟨equivalent.mpr (wrapped t),?_⟩⟩
  · intro k h
    apply fourteen t (a:=0) (b:=0) (axis (equivalent.mp h))
    intro x y s;exact Or.inl (by simpa)
  intro k h
  exact entropy t _ (equivalent.mp h)
theorem sameAnswers {n:ℕ} (X Y:ℕ→Prop):
    matchOn n (family n 1 1 1) X Y ↔ matchOn n (family n 1 1 2) X Y:=by
  obtain ⟨x,y,h,f⟩:=summary n X
  obtain ⟨u,v,g,l⟩:=summary n Y
  have k (w:Bool):matchOn n (family n 1 1 (budget w)) X Y ↔ x=u ∧ y=v:=by
    constructor
    · intro r
      apply separate h g w
      intro i j a
      rw [←f w i j a,←l w i j a,r _ _ a]
    rintro ⟨rfl,rfl⟩ i j e
    rw [f w i j e,l w i j e]
  exact (k false).trans (k true).symm
#print axioms budgetGap
#print axioms sameAnswers
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 2400000
def pad (n m x:ℕ):ℕ:=if x<n then x else m
variable {n m d:ℕ} {w:Bool}
theorem shrinkCut (le:n≤m) (p q:ℕ) (ok:legal w m p q):
    ∃u v,legal w n u v ∧ ∀x y,worlds n x y→
    (pad n m x<p ∨ pad n m y<q ↔ x<u ∨ y<v):=by
  by_cases c:m<p ∨ m<q
  · refine ⟨n+1,0,Or.inr (Or.inl rfl),?_⟩
    intro x y h;unfold worlds at h;unfold pad;split_ifs <;> omega
  by_cases b:n<p+q
  · refine ⟨n,0,Or.inr (Or.inl rfl),?_⟩
    intro x y h;unfold worlds at h;unfold pad;split_ifs <;> omega
  refine ⟨p,q,?_,?_⟩
  · unfold legal at *
    rcases ok with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr ⟨h.1,by omega⟩)
  intro x y h;unfold worlds at h;unfold pad;split_ifs <;> omega
theorem project {A B:Region} (le:n≤m) (s:Plan w m d A)
    (e:∀x y,B x y→A (pad n m x) (pad n m y) ∧ worlds n x y):Plan w n d B:=by
  induction s generalizing B with
  | leaf h=>
    apply Plan.leaf
    intro x y u v a b
    obtain ⟨g,i⟩:=e _ _ a
    obtain ⟨j,k⟩:=e _ _ b
    have eq:=h _ _ _ _ g j
    unfold worlds at i k
    unfold pad at eq
    split_ifs at eq <;> omega
  | cut p q h _ _ L R=>
    obtain ⟨u,v,g,c⟩:=shrinkCut le p q h
    apply Plan.cut u v g
    · apply L
      intro x y a
      have f:=e _ _ a.1
      exact ⟨⟨f.1,(c x y f.2).mpr a.2⟩,f.2⟩
    apply R
    intro x y a
    have f:=e _ _ a.1
    have eq:=c x y f.2
    have l:=a.2
    exact ⟨⟨f.1,by omega⟩,f.2⟩
theorem monotoneDepth (le:n≤m) (s:Suite w m d (worlds m)):Suite w n d (worlds n):=by
  apply equivalent.mpr
  apply project le (equivalent.mp s)
  intro x y a
  refine ⟨?_,a⟩
  unfold worlds at *
  unfold pad;split_ifs <;> omega
theorem wideBand (t:ℕ) (hi:n≤14*2^t) (lo:2*(64*(2^t*2^t))<n*(n+1)+2):
    Exact true n (2*t+7):=by
  refine ⟨monotoneDepth hi (budgetGap t).2.1,?_⟩
  intro k s
  have e:=info (equivalent.mp s) (insert (n,n) (pts n)) (by
    intro z a
    rcases Finset.mem_insert.mp a with rfl|b
    · exact Or.inr ⟨rfl,rfl⟩
    exact inPts z b)
  have miss:(n,n)∉pts n:=by
    intro h
    obtain ⟨i,u,v⟩:=Finset.mem_biUnion.mp h
    obtain ⟨j,f,g⟩:=Finset.mem_image.mp v
    rw [Finset.mem_range] at u f
    simp only [Prod.mk.injEq] at g
    omega
  rw [Finset.card_insert_of_notMem miss] at e
  by_contra! lt
  have v:=e.trans (Nat.pow_le_pow_right (by decide:0<2) (show k≤6+(t+t) by omega))
  rw [pow_add,pow_add] at v
  have h:=cardPts n
  norm_num at v
  omega
theorem narrowBand (t:ℕ) (lo:14*2^t≤n) (hi:n<16*2^t):Exact false n (2*t+8):=by
  refine ⟨equivalent.mpr ?_,fun k s=>(budgetGap t).1.2 k (monotoneDepth lo s)⟩
  rw [show 2*t+8=(t+4)+(t+4) by omega]
  apply box _ _ _ _ _ 0 0
  intro x y h
  unfold worlds at h
  rw [pow_add];norm_num;omega
#print axioms monotoneDepth
#print axioms wideBand
#print axioms narrowBand
end Audit.PathPeriod.Profile.Windows.Threshold.Depth

namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 3000000
-- The sole two-ended question is public and asked before any feedback.
def FirstOnly (n p q d:ℕ):Prop:=
  family n 1 1 2 (n+1-q) p ∧
  Suite false n d (fun x y=>worlds n x y ∧ asks n (n+1-q) p x y) ∧
  Suite false n d (fun x y=>worlds n x y ∧ ¬asks n (n+1-q) p x y)
theorem firstOnly (t:ℕ) {n:ℕ} (lo:5*2^t<n) (hi:n≤14*2^t):
    FirstOnly n (2^t) (4*2^t) (2*t+6):=by
  have pos:0<2^t:=by positivity
  have c (x y:ℕ) (u:worlds n x y):asks n (n+1-4*2^t) (2^t) x y ↔ x<2^t ∨ y<4*2^t:=by
    unfold worlds at u
    unfold asks inside;split_ifs <;>omega
  have e (x y:ℕ) (u:worlds n x y):
      worlds (14*2^t) (pad n (14*2^t) x) (pad n (14*2^t) y) ∧
      ((pad n (14*2^t) x<2^t ∨ pad n (14*2^t) y<4*2^t) ↔ x<2^t ∨ y<4*2^t):=by
    unfold worlds at *
    unfold pad;split_ifs <;>omega
  refine ⟨back (w:=true) ⟨by omega,by omega,by omega,by omega,Or.inr (Or.inr ⟨rfl,by omega⟩)⟩,?_,?_⟩
  · apply toSuite (A:=fun x y=>worlds n x y ∧ (x<2^t ∨ y<4*2^t))
    · apply project hi (hitSide t)
      intro x y h
      obtain ⟨g,v⟩:=e x y h.1
      exact ⟨⟨g,v.mpr h.2⟩,h.1⟩
    intro x y h
    exact ⟨⟨h.1,(c x y h.1).mp h.2⟩,h.1⟩
  apply toSuite (A:=fun x y=>worlds n x y ∧ (2^t≤x ∧ 4*2^t≤y))
  · apply project hi (missSide t)
    intro x y h
    obtain ⟨g,v⟩:=e x y h.1
    have w:=h.2
    exact ⟨⟨g,by omega⟩,h.1⟩
  intro x y h
  have a:=h.2
  rw [c x y h.1] at a
  exact ⟨⟨h.1,by omega⟩,h.1⟩
#print axioms firstOnly
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
set_option maxHeartbeats 3500000
def required (n v u:ℕ):Prop:=(v=1 ∧ 1≤u ∧ u<n) ∨ (u=n ∧ 1<v ∧ v≤n)
def tells (n:ℕ) (F:ℕ→ℕ→Prop):Prop:=
  ∀x y z t,worlds n x y→worlds n z t→
    (∀v u,F v u→(asks n v u x y ↔ asks n v u z t))→x=z ∧ y=t
theorem properWorks {n:ℕ} (hn:2≤n):tells n (required n):=by
  intro x y z t h k f
  have row (a:ℕ) (l:0<a) (m:a<n):x<a↔z<a:=by
    have e:=(frontProbe (n:=n) (w:=false) a l (by omega)).2
    rw [←e _ _ h,←e _ _ k,f _ _ (Or.inl ⟨rfl,l,m⟩)]
  have col (a:ℕ) (l:0<a) (m:a<n):y<a↔t<a:=by
    have e:=(rearProbe (n:=n) (w:=false) a l (by omega)).2
    rw [←e _ _ h,←e _ _ k,f _ _ (Or.inr ⟨rfl,by omega,by omega⟩)]
  have aux (a b:ℕ) (e:∀i,0<i→i<n→(a<i↔b<i)):a=b ∨ (n≤a+1 ∧ n≤b+1):=by
    by_cases l:a+1<n
    · have:=e (a+1) (by omega) l
      by_cases u:b<a
      · have:=e (b+1) (by omega) (by omega);omega
      omega
    by_cases m:b+1<n
    · have:=e (b+1) (by omega) m;omega
    omega
  have:=aux x z row
  have c:=aux y t col
  unfold worlds at h k
  omega
theorem fixedCriterion {n:ℕ} {w:Bool} {F:ℕ→ℕ→Prop} (hn:2≤n)
    (legalF:∀v u,F v u→family n 1 1 (budget w) v u):
    tells n F ↔ ∀v u,required n v u→F v u:=by
  constructor
  · intro good v u need
    rcases need with ⟨rfl,a,b⟩|⟨eq,a,b⟩
    · by_contra c
      have h:=good (u-1) 0 u 0 (Or.inl (by omega)) (Or.inl (by omega)) (by
        intro i j f
        have l:=shape (legalF i j f)
        have n1:i≠1 ∨ j≠u:=by
          by_contra! h;rw [h.1,h.2] at f;contradiction
        unfold asks inside;split_ifs <;> omega)
      omega
    subst u
    by_contra c
    have h:=good 0 (n-v) 0 (n-v+1) (Or.inl (by omega)) (Or.inl (by omega)) (by
      intro i j f
      have l:=shape (legalF i j f)
      have n1:i≠v ∨ j≠n:=by
        by_contra! h;rw [h.1,h.2] at f;contradiction
      unfold asks inside;split_ifs <;> omega)
    omega
  intro all x y r s e g z
  exact properWorks hn x y r s e g (fun v u h=>z _ _ (all _ _ h))
open Finset
def fixedList (n:ℕ):Finset (ℕ×ℕ):=
  ((range (n-1)).image fun k=>(1,k+1)) ∪ ((range (n-1)).image fun k=>(k+2,n))
theorem memList (n v u:ℕ):(v,u)∈fixedList n↔required n v u:=by
  simp only [fixedList,mem_union,mem_image,mem_range,Prod.mk.injEq,required]
  constructor
  · rintro (⟨k,h,e⟩|⟨k,h,e⟩) <;> omega
  rintro (a|b)
  · exact Or.inl ⟨u-1,by omega,by omega⟩
  exact Or.inr ⟨v-2,by omega,by omega⟩
theorem countList (n:ℕ):(fixedList n).card=2*n-2:=by
  unfold fixedList
  have a:Function.Injective (fun k:ℕ=>((1:ℕ),k+1)):=by intro x y e;simp at e;exact e
  have b:Function.Injective (fun k:ℕ=>(k+2,n)):=by intro x y e;simp at e;exact e
  rw [card_union_of_disjoint,card_image_of_injective _ a,card_image_of_injective _ b,card_range]
  · omega
  simp only [disjoint_left,mem_image,mem_range]
  rintro z ⟨k,_,rfl⟩ ⟨u,_,h⟩
  simp at h
theorem permitted {n v u:ℕ} (w:Bool) (h:required n v u):family n 1 1 (budget w) v u:=by
  apply back
  unfold required at h
  omega
#print axioms permitted
#print axioms fixedCriterion
#print axioms countList
#print axioms memList
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
