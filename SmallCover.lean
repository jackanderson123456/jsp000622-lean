import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset

namespace SmallCover

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A vertex set is homogeneous if every two distinct vertices have the same edge color. -/
def Homogeneous (edge : α → α → Bool) (s : Finset α) : Prop :=
  ∃ color : Bool, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → edge x y = color

instance (edge : α → α → Bool) (s : Finset α) : Decidable (Homogeneous edge s) :=
  inferInstanceAs (Decidable (∃ color : Bool, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → edge x y = color))

/-- Assign each vertex one of the given number of homogeneous classes. -/
def Covers (edge : α → α → Bool) (s : Finset α) (k : ℕ) : Prop :=
  ∃ f : α → Fin k, ∀ i, Homogeneous edge (s.filter fun x => f x = i)

theorem Homogeneous.mono {edge : α → α → Bool} {s t : Finset α}
    (h : Homogeneous edge t) (hst : s ⊆ t) : Homogeneous edge s := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun x hx y hy hxy => hc x (hst hx) y (hst hy) hxy⟩

theorem Homogeneous.image {edge : α → α → Bool} {edge' : β → β → Bool}
    {s : Finset α} (h : Homogeneous edge s) (f : α → β)
    (hf : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → edge' (f x) (f y) = edge x y) :
    Homogeneous edge' (s.image f) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  rw [hf x hx y hy hab]
  exact hc x hx y hy (fun hxy => hab (congrArg f hxy))

theorem Covers.mono {edge : α → α → Bool} {s t : Finset α} {k : ℕ}
    (h : Covers edge t k) (hst : s ⊆ t) : Covers edge s k := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun i => (hf i).mono ?_⟩
  intro x hx
  exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

theorem Covers.add_class {edge : α → α → Bool} {s t : Finset α} {k : ℕ}
    (ht : Homogeneous edge t) (h : Covers edge (s \ t) k) :
    Covers edge s (k + 1) := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun x => if x ∈ t then 0 else (f x).succ, ?_⟩
  intro i
  refine Fin.cases (ht.mono ?_) (fun j => (hf j).mono ?_) i
  · intro x hx
    by_contra hxt
    have h := (Finset.mem_filter.mp hx).2
    simp [hxt] at h
  · intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    have hxt : x ∉ t := by
      intro ht'
      simp [ht'] at hc
      exact Fin.succ_ne_zero j hc.symm
    simp [hxt] at hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, hxt⟩, hc⟩

theorem Covers.of_homogeneous {edge : α → α → Bool} {s : Finset α}
    (h : Homogeneous edge s) : Covers edge s 1 :=
  ⟨fun _ => 0, fun _ => h.mono (Finset.filter_subset _ _)⟩

theorem Homogeneous.of_card_le_two {edge : α → α → Bool}
    (hsymm : ∀ x y, edge x y = edge y x) {s : Finset α} (hs : s.card ≤ 2) :
    Homogeneous edge s := by
  classical
  by_cases hp : ∃ x ∈ s, ∃ y ∈ s, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hp
    have heq : ({x, y} : Finset α) = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      · simpa [hxy] using hs
    rw [← heq]
    refine ⟨edge x y, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact hsymm _ _
    · exact (hab rfl).elim
  · exact ⟨false, fun x hx y hy hxy => (hp ⟨x, hx, y, hy, hxy⟩).elim⟩

theorem card_lt_of_small_check {edge : α → α → Bool} [Fintype α] {r : ℕ}
    (check : ∀ t ∈ (Finset.univ : Finset α).powersetCard r, ¬ Homogeneous edge t)
    {s : Finset α} (h : Homogeneous edge s) : s.card < r := by
  by_contra! hn
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq hn
  exact check t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩) (h.mono ht)

end SmallCover
