import GapMass
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Finset
set_option maxHeartbeats 1800000
variable {n t : ℕ} {S G : Finset ℕ} {A : Region}

theorem orderedMap (sub : S ⊆ range n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, i<S.card → f i ∈ S) ∧
    ∀ a ∈ S, ∃ i, i<S.card ∧ f i = a := by
  let e := S.orderEmbOfFin rfl
  let f (i : ℕ) := if w : i<S.card then e ⟨i,w⟩ else n+i
  have mem (i : Fin S.card) : e i ∈ S := orderEmbOfFin_mem S rfl i
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    change i<j at h
    unfold f
    split_ifs with a b c
    · exact e.strictMono (show (⟨i,a⟩ : Fin S.card) < ⟨j,b⟩ from h)
    · have := mem_range.mp (sub (mem ⟨i,a⟩))
      omega
    · omega
    · omega
  · intro i a
    unfold f
    rw [dif_pos a]
    exact mem _
  intro a h
  have u : a ∈ univ.image e := by rw [show univ.image e = S from image_orderEmbOfFin_univ S rfl];exact h
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  exact ⟨i.val,i.isLt,by simp [f,i.isLt]⟩

-- The clipped obstruction embeds inside any ordered subset with a long common middle.
theorem clipEmbed (sub : S ⊆ range n) (core : G ⊆ S) (many : 64*2^t<G.card)
    (tree : Axis (2*t+12) A)
    (maps : ∀ i ∈ S, ∀ j ∈ S, i≤j →
      (¬∀ a ∈ G, a<i) → (¬∀ a ∈ G, j<a) → A i (n-1-j)) :
    S.card < 80*2^t := by
  by_contra! huge
  obtain ⟨f,ord,mem,onto⟩ := orderedMap sub
  let m := S.card
  have bound (i : ℕ) (a : i<m) : f i<n := mem_range.mp (sub (mem i a))
  let g (j : ℕ) := if j<m then n-1-f (m-1-j) else n+j
  have asc : StrictMono g := by
    intro i j h
    change i<j at h
    unfold g
    split_ifs with a b c
    · have u := ord (show m-1-j<m-1-i by omega)
      have v := bound (m-1-i) (by omega)
      omega
    · omega
    · omega
    · omega
  have small : Axis (2*t+12) (Clip (80*2^t) (64*2^t)) := by
    apply move tree _ _ (strictCuts _ ord) (strictCuts _ asc)
    · rintro x y ⟨s,p,q⟩
      change 80*2^t ≤ m at huge
      have ym : y<m := by omega
      have k : m-1-y<m := by omega
      unfold g
      rw [if_pos ym]
      apply maps _ (mem x (by change x<m;omega)) _ (mem _ k) (ord.monotone (by omega))
      · intro all
        have sub' : G ⊆ (range x).image f := by
          intro a z
          obtain ⟨i,_,rfl⟩ := onto a (core z)
          exact mem_image.mpr ⟨i,mem_range.mpr (ord.lt_iff_lt.mp (all _ z)),rfl⟩
        have u := (card_le_card sub').trans card_image_le
        rw [card_range] at u
        omega
      · intro all
        have sub' : G ⊆ (range y).image (fun j => f (m-1-j)) := by
          intro a z
          obtain ⟨i,w,rfl⟩ := onto a (core z)
          have u := ord.lt_iff_lt.mp (all _ z)
          change i<m at w
          exact mem_image.mpr ⟨m-1-i,mem_range.mpr (by omega),by rw [show m-1-(m-1-i)=i by omega]⟩
        have u := (card_le_card sub').trans card_image_le
        rw [card_range] at u
        omega
    · exact fun _ _ _ _ _ _ a b => ⟨ord.injective a,asc.injective b⟩
  have w := clip80 t (a:=0) (b:=0) small (by intro x y h;simpa using h)
  omega
#print axioms clipEmbed
end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
