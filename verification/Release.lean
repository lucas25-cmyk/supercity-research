import BankFloor
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 1800000

def extendAt (B : Family4) (u v : ℕ) : Family4 := fun e => B e ∨ e = {u,v}

/-- Moving one endpoint of an existing edge to a fresh site preserves
    the local representative constraint. -/
theorem releaseLocal {u v w : ℕ} {c d : Finset ℕ}
    (h : Local4 {u,w} c d) (uw : u ≠ w) (uv : u ≠ v)
    (hc : c.card=2) (hd : d.card=2) (vc : v ∉ c) (vd : v ∉ d) :
    Local4 {u,v} c d := by
  have a : ({u,w} : Finset ℕ).card=2 := by simp [uw]
  have b : ({u,v} : Finset ℕ).card=2 := by simp [uv]
  have e := (localEquiv a hc hd).mpr h
  apply (localEquiv b hc hd).mp
  have sub : ({u,w} : Finset ℕ) ∪ c ∪ d ⊆ insert w (insert u (c ∪ d)) := by
    intro i hi
    simp only [mem_union,mem_insert,mem_singleton] at *
    tauto
  have m := card_le_card sub
  have k := card_insert_le w (insert u (c ∪ d))
  have nov : v ∉ insert u (c ∪ d) := by simp [Ne.symm uv,vc,vd]
  have eq : ({u,v} : Finset ℕ) ∪ c ∪ d = insert v (insert u (c ∪ d)) := by
    ext i
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  rw [eq,card_insert_of_notMem nov]
  omega

theorem releaseVertex {A B C D I : Family4} {u v w : ℕ}
    (old : Graphic4 A B C D) (fresh : v ∈ install 1)
    (edge : B {u,w}) (uw : u ≠ w)
    (b : ∀ e, B e → v ∉ e) (c : ∀ e, C e → v ∉ e) (d : ∀ e, D e → v ∉ e)
    (newI : Simple4 I) (ia : Apart4 I B) (ic : Apart4 I C) (id : Apart4 I D)
    (iv : ∀ e, I e → v ∉ e) : Graphic4 I (extendAt B u v) C D := by
  obtain ⟨_,sb,sc,sd,_,_,_,bc,bd,cd,localOld⟩ := old
  have first : u ∈ ({u,w} : Finset ℕ) := by simp
  have uv : u ≠ v := by intro q; exact b _ edge (q ▸ first)
  have su : u ∈ install 1 := (sb.small _ edge).1 first
  have sn : Simple4 (extendAt B u v) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro e (h|rfl)
      · exact sb.small _ h
      · exact ⟨by intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption,by simp [uv]⟩
    · apply restrictAxis sb.tree
      rintro x y ⟨m,h⟩
      exact ⟨m,fun a t => h a (.inl t)⟩
    · rintro e (h|rfl)
      · exact sb.pairs _ h
      · simp [uv]
  refine ⟨newI,sn,sc,sd,?_,ic,id,?_,?_,cd,?_⟩
  · rintro a h e (r|rfl)
    · exact ia _ h _ r
    · apply disjoint_left.mpr
      intro i hi m
      rcases mem_insert.mp m with rfl|q
      · exact disjoint_left.mp (ia a h _ edge) hi first
      · exact iv a h ((mem_singleton.mp q) ▸ hi)
  · exact fun h => bc fun a ha => h a (.inl ha)
  · exact fun h => bd fun a ha => h a (.inl ha)
  · rintro e (s|rfl) o ho p hp
    · exact localOld e s o ho p hp
    · exact releaseLocal (localOld _ edge _ ho _ hp) uw uv
        (sc.pairs _ ho) (sd.pairs _ hp) (c _ ho) (d _ hp)

theorem releaseSupport {B : Family4} {u w i : ℕ} (e : B {u,w}) (k : i < 32) :
    supportRight 32 (extendAt B u (80+i)) = insert i (supportRight 32 B) := by
  classical
  ext j
  simp only [supportRight, mem_filter, mem_range, extendAt, mem_insert]
  constructor
  · rintro ⟨hj,a,(h|rfl),r⟩
    · exact .inr ⟨hj,a,h,r⟩
    · simp only [mem_insert,mem_singleton] at r
      rcases r with h|h
      · exact .inr ⟨hj,_,e,mem_insert.mpr (.inl h)⟩
      · exact .inl (by omega)
  · rintro (rfl|⟨h,a,g,q⟩)
    · exact ⟨k,_,.inr rfl,by simp⟩
    · exact ⟨h,a,.inl g,q⟩

#print axioms releaseLocal
#print axioms releaseVertex
#print axioms releaseSupport
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
