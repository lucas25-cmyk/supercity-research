import Endpoint
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth
open Finset
set_option maxHeartbeats 2400000
variable {A B:Region} {d n:ℕ}
def Cuts (f:ℕ→ℕ):Prop:=∀k,∃j,∀x,f x<k↔x<j
theorem move (s:Axis d A) (f g:ℕ→ℕ) (u:Cuts f) (v:Cuts g)
    (maps:∀x y,B x y→A (f x) (g y))
    (inj:∀x y i j,B x y→B i j→f x=f i→g y=g j→x=i ∧ y=j):Axis d B:=by
  induction s generalizing B with
  | leaf h=>
    apply Axis.leaf
    intro x y i j a b
    have e:=h _ _ _ _ (maps _ _ a) (maps _ _ b)
    exact inj _ _ _ _ a b e.1 e.2
  | row k _ _ l r=>
    obtain ⟨p,h⟩:=u k
    apply Axis.row p
    · apply l
      · exact fun x y a=>⟨maps _ _ a.1,(h x).mpr a.2⟩
      exact fun x y i j a b=>inj _ _ _ _ a.1 b.1
    apply r
    · intro x y a
      have:=h x
      have t:=a.2
      exact ⟨maps _ _ a.1,by omega⟩
    exact fun x y i j a b=>inj _ _ _ _ a.1 b.1
  | col k _ _ l r=>
    obtain ⟨p,h⟩:=v k
    apply Axis.col p
    · apply l
      · exact fun x y a=>⟨maps _ _ a.1,(h y).mpr a.2⟩
      exact fun x y i j a b=>inj _ _ _ _ a.1 b.1
    apply r
    · intro x y a
      have:=h y
      have t:=a.2
      exact ⟨maps _ _ a.1,by omega⟩
    exact fun x y i j a b=>inj _ _ _ _ a.1 b.1
theorem restrictAxis (s:Axis d A) (h:∀x y,B x y→A x y):Axis d B:=
  move s id id (fun k=>⟨k,fun _=>Iff.rfl⟩) (fun k=>⟨k,fun _=>Iff.rfl⟩) h
    (fun _ _ _ _ _ _ a b=>⟨a,b⟩)
def upAt (z x:ℕ):ℕ:=if x<z then x else x+1
def downAt (z x:ℕ):ℕ:=if x≤z then x else x-1
theorem upCuts (z:ℕ):Cuts (upAt z):=by
  intro k;refine ⟨downAt z k,?_⟩;intro x
  unfold upAt downAt;split_ifs <;>omega
theorem downCuts (z:ℕ):Cuts (downAt z):=by
  intro k;refine ⟨if k≤z then k else k+1,?_⟩;intro x
  unfold downAt;split_ifs <;>omega
theorem upDown (x z:ℕ) (h:x≠z):upAt z (downAt z x)=x:=by
  unfold upAt downAt;split_ifs <;>omega
theorem downUp (x z:ℕ):downAt z (upAt z x)=x:=by
  unfold upAt downAt;split_ifs <;>omega
-- Zero-based contacts. The extra state (n,n) represents no alarms.
def misses (n:ℕ) (P:Finset ℕ):Region:=fun x y=>
 (x=n ∧ y=n) ∨ (x+y<n ∧ x∉P ∧ n-1-y∉P)
def hits (n:ℕ) (P:Finset ℕ):Region:=fun x y=>
 ∃i∈P,x≤i ∧ i+y<n
def wired (n d:ℕ) (P:Finset ℕ):Prop:=Axis d (hits n P) ∧ Axis d (misses n P)
def eraseAt (z:ℕ) (P:Finset ℕ):Finset ℕ:=(P.erase z).image (downAt z)
variable {P Q:Finset ℕ} {z:ℕ}
theorem eraseMem (x z:ℕ) (P:Finset ℕ):x∈eraseAt z P↔upAt z x∈P:=by
  simp only [eraseAt,mem_image,mem_erase]
  constructor
  · rintro ⟨a,⟨g,h⟩,rfl⟩
    rwa [upDown _ _ g]
  exact fun h=>⟨upAt z x,⟨by unfold upAt;split_ifs <;> omega,h⟩,downUp _ _⟩
theorem eraseSize (e:z∈P):(eraseAt z P).card=P.card-1:=by
  unfold eraseAt
  rw [card_image_of_injOn,card_erase_of_mem e]
  intro a h b g l
  rw [← upDown a z (mem_erase.mp h).1,← upDown b z (mem_erase.mp g).1,l]
theorem atMiss (hz:z≤n) (x y:ℕ):
    misses (n+1) P (upAt z x) (upAt (n-z) y) ↔ misses n (eraseAt z P) x y:=by
  unfold misses
  rw [eraseMem,eraseMem]
  by_cases b:y<n
  · have e:n+1-1-upAt (n-z) y=upAt z (n-1-y):=by
      unfold upAt;split_ifs <;>omega
    have l:upAt z x+upAt (n-z) y<n+1 ↔ x+y<n:=by unfold upAt;split_ifs <;>omega
    have g:upAt (n-z) y≠n+1:=by unfold upAt;split_ifs <;>omega
    rw [e,l];simp [g,show y≠n by omega]
  unfold upAt;split_ifs <;>omega
theorem avoid (hz:z≤n) (e:z∈P) {x y:ℕ} (a:misses (n+1) P x y):x≠z ∧ y≠n-z:=by
  unfold misses at a
  rcases a with h|⟨_,g,r⟩
  · omega
  exact ⟨fun l=>g (l.symm ▸ e),fun h=>r (by rw [show n+1-1-y=z by omega];exact e)⟩
theorem eraseMiss (hz:z≤n) (e:z∈P):
   Axis d (misses (n+1) P) ↔ Axis d (misses n (eraseAt z P)):=by
  constructor
  · intro s
    apply move s (upAt z) (upAt (n-z)) (upCuts _) (upCuts _)
    · exact fun x y=>(atMiss hz x y).mpr
    intro x y i j _ _ a b
    exact ⟨by rw [← downUp x z,a,downUp],by rw [← downUp y (n-z),b,downUp]⟩
  intro s
  apply move s (downAt z) (downAt (n-z)) (downCuts _) (downCuts _)
  · intro x y a
    have l:=avoid hz e a
    rw [←atMiss hz,upDown _ _ l.1,upDown _ _ l.2]
    exact a
  intro x y i j u v a b
  have l:=avoid hz e u
  have r:=avoid hz e v
  exact ⟨by rw [←upDown _ _ l.1,a,upDown _ _ r.1],by rw [←upDown _ _ l.2,b,upDown _ _ r.2]⟩
theorem missNone (n:ℕ):misses n ∅=worlds n:=by
  funext x y
  simp [misses,worlds,or_comm]
theorem compress (h:P⊆range n): Axis d (misses n P) ↔ Axis d (worlds (n-P.card)):=by
  induction n generalizing P with
  | zero=>
    have:P=∅:=by simpa using h
    subst P;simp [missNone]
  | succ n ih=>
    by_cases f:P.Nonempty
    · obtain ⟨k,b⟩:=f
      have l:k≤n:=Nat.le_of_lt_succ (mem_range.mp (h b))
      have w:eraseAt k P⊆range n:=by
        intro x g
        have v:=mem_range.mp (h ((eraseMem _ _ _).mp g))
        rw [mem_range];unfold upAt at v;split_ifs at v <;>omega
      have pos:=card_pos.mpr (show P.Nonempty from ⟨k,b⟩)
      rw [eraseMiss l b,ih w,eraseSize b,show n-(P.card-1)=n+1-P.card by omega]
    have p:=not_nonempty_iff_eq_empty.mp f
    subst P
    simp [missNone]
#print axioms compress
end Audit.PathPeriod.Profile.Windows.Threshold.Depth
