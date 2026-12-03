import SmallCover
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin

namespace SmallCover

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def InColor (edge : α → α → Bool) (s : Finset α) (c : Bool) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → edge x y = c

private theorem InColor.insert_vertex {edge : α → α → Bool}
    (hsymm : ∀ a b, edge a b = edge b a) {c : Bool} {s : Finset α}
    {v : α} (hs : InColor edge s c) (hv : ∀ x ∈ s, edge v x = c) :
    InColor edge (insert v s) c := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hv _ hy'
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hsymm _ _).trans (hv _ hx')
    · exact hs _ hx' _ hy' hxy

private theorem InColor.small_pair {edge : α → α → Bool}
    (hsymm : ∀ a b, edge a b = edge b a) {x y : α} :
    InColor edge {x, y} (edge x y) := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact hsymm _ _
  · exact (hab rfl).elim

private theorem abundant_color {s : Finset α} {v : α} (hv : v ∈ s)
    (edge : α → α → Bool) {k : ℕ} (hk : 2 * k ≤ s.card) :
    ∃ c : Bool, k ≤ ((s.erase v).filter fun x => edge v x = c).card := by
  have hpartition := Finset.card_filter_add_card_filter_not (s := s.erase v)
    (fun x => edge v x = true)
  have herase := Finset.card_erase_of_mem hv
  have hfalse : (s.erase v).filter (fun x => ¬ edge v x = true) =
      (s.erase v).filter (fun x => edge v x = false) := by
    ext x
    simp
  rw [hfalse, herase] at hpartition
  by_cases ht : k ≤ ((s.erase v).filter fun x => edge v x = true).card
  · exact ⟨true, ht⟩
  · refine ⟨false, ?_⟩
    omega

theorem three_of_six {edge : α → α → Bool} (hsymm : ∀ a b, edge a b = edge b a)
    {s : Finset α} (hs : 6 ≤ s.card) :
    ∃ t ⊆ s, t.card = 3 ∧ Homogeneous edge t := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨c, hc⟩ := abundant_color hv edge (k := 3) hs
  let side := (s.erase v).filter fun x => edge v x = c
  have hside (x : α) (hx : x ∈ side) : x ∈ s ∧ x ≠ v ∧ edge v x = c := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1, he⟩
  by_cases hh : ∃ x ∈ side, ∃ y ∈ side, x ≠ y ∧ edge x y = c
  · obtain ⟨x, hx, y, hy, hxy, he⟩ := hh
    refine ⟨{v, x, y}, ?_, ?_, ⟨c, ?_⟩⟩
    · exact Finset.insert_subset_iff.mpr ⟨hv, Finset.insert_subset_iff.mpr
        ⟨(hside _ hx).1, Finset.singleton_subset_iff.mpr (hside _ hy).1⟩⟩
    · simp [(hside _ hx).2.1.symm, (hside _ hy).2.1.symm, hxy]
    · apply InColor.insert_vertex hsymm
      · simpa [he] using (InColor.small_pair hsymm (x := x) (y := y))
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (hside _ hx).2.2
        · exact (hside _ hy).2.2
  · obtain ⟨t, ht, hct⟩ := Finset.exists_subset_card_eq hc
    refine ⟨t, fun x hx => (hside _ (ht hx)).1, hct, ⟨!c, ?_⟩⟩
    intro a ha b hb hab
    have hnot : edge a b ≠ c := fun h => hh ⟨a, ht ha, b, ht hb, hab, h⟩
    cases c <;> cases h : edge a b <;> simp_all

private theorem four_or_three_type [Fintype α] (hsize : Fintype.card α = 9)
    {edge : α → α → Bool} (hsymm : ∀ a b, edge a b = edge b a)
    (hloop : ∀ a, edge a a = false) :
    (∃ t : Finset α, t.card = 3 ∧ InColor edge t true) ∨
      (∃ t : Finset α, t.card = 4 ∧ InColor edge t false) := by
  classical
  by_cases htri : ∃ t : Finset α, t.card = 3 ∧ InColor edge t true
  · exact Or.inl htri
  right
  let G : SimpleGraph α :=
    { Adj := fun x y => edge x y = true
      symm := ⟨fun x y h => (hsymm y x).trans h⟩
      loopless := ⟨fun x h => Bool.false_ne_true ((hloop x).symm.trans h)⟩ }
  have hg (x y : α) : y ∈ G.neighborFinset x ↔ edge x y = true :=
    G.mem_neighborFinset _ _
  by_cases hlarge : ∃ x, 4 ≤ G.degree x
  · obtain ⟨x, hx⟩ := hlarge
    obtain ⟨t, ht, hct⟩ := Finset.exists_subset_card_eq
      (show 4 ≤ (G.neighborFinset x).card from hx)
    refine ⟨t, hct, ?_⟩
    intro a ha b hb hab
    cases h : edge a b
    · rfl
    · exfalso
      have hax : a ≠ x := by
        intro he
        subst a
        have habsurd := (hg x x).mp (ht ha)
        simp [hloop] at habsurd
      have hbx : b ≠ x := by
        intro he
        subst b
        have habsurd := (hg x x).mp (ht hb)
        simp [hloop] at habsurd
      apply htri
      refine ⟨{x, a, b}, by simp [hax.symm, hbx.symm, hab], ?_⟩
      apply InColor.insert_vertex hsymm
      · simpa [h] using (InColor.small_pair hsymm (x := a) (y := b))
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hg _ _).mp (ht ha)
        · exact (hg _ _).mp (ht hb)
  · have hsmall : ∃ x, G.degree x ≤ 2 := by
      by_contra! hn
      have heq (x : α) : G.degree x = 3 := by
        have hlt : ¬ 4 ≤ G.degree x := fun hx => hlarge ⟨x, hx⟩
        have := hn x
        omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp only [heq, Finset.sum_const, Finset.card_univ, hsize, smul_eq_mul] at hsum
      omega
    obtain ⟨x, hx⟩ := hsmall
    let r := (Finset.univ : Finset α) \ insert x (G.neighborFinset x)
    have hr : 6 ≤ r.card := by
      have hu : (Finset.univ : Finset α).card = 9 := by simpa using hsize
      have hi : (insert x (G.neighborFinset x)).card ≤ 3 := by
        have he := Finset.card_insert_le (s := G.neighborFinset x) (a := x)
        change (G.neighborFinset x).card ≤ 2 at hx
        omega
      dsimp [r]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hu]
      omega
    obtain ⟨t, ht, hct, c, hc⟩ := three_of_six hsymm hr
    have hc' : InColor edge t false := by
      cases c
      · exact hc
      · exact (htri ⟨t, hct, hc⟩).elim
    have hxt : x ∉ t := by
      intro h
      exact (Finset.mem_sdiff.mp (ht h)).2 (Finset.mem_insert_self _ _)
    refine ⟨insert x t, by simp [hxt, hct], InColor.insert_vertex hsymm hc' ?_⟩
    intro y hy
    cases h : edge x y
    · rfl
    · exact ((Finset.mem_sdiff.mp (ht hy)).2
        (Finset.mem_insert_of_mem ((hg _ _).mpr h))).elim

theorem four_or_three {edge : α → α → Bool}
    (hsymm : ∀ a b, edge a b = edge b a) (hloop : ∀ a, edge a a = false)
    {s : Finset α} (hs : 9 ≤ s.card) :
    (∃ t ⊆ s, t.card = 3 ∧ InColor edge t true) ∨
      (∃ t ⊆ s, t.card = 4 ∧ InColor edge t false) := by
  classical
  obtain ⟨u, hu, hcu⟩ := Finset.exists_subset_card_eq hs
  let e (x y : ↑u) := edge x.val y.val
  have hsz : Fintype.card ↑u = 9 := by simpa using hcu
  have hm {c : Bool} {k : Nat} (h : ∃ t : Finset ↑u, t.card = k ∧ InColor e t c) :
      ∃ t ⊆ s, t.card = k ∧ InColor edge t c := by
    obtain ⟨t, ht, hc⟩ := h
    refine ⟨t.image Subtype.val, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hu y.property
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht]
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact hc x hx y hy (fun he => hab (congrArg Subtype.val he))
  exact (four_or_three_type hsz (edge := e) (fun x y => hsymm _ _)
    (fun x => hloop _)).imp hm hm

theorem four_of_eighteen {edge : α → α → Bool}
    (hsymm : ∀ a b, edge a b = edge b a)
    {s : Finset α} (hs : 18 ≤ s.card) :
    ∃ t ⊆ s, t.card = 4 ∧ Homogeneous edge t := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨c, hc⟩ := abundant_color hv edge (k := 9) hs
  let side := (s.erase v).filter fun x => edge v x = c
  let e (x y : α) := if x = y then false else edge x y == c
  have he_symm (x y : α) : e x y = e y x := by
    by_cases h : x = y
    · subst y
      rfl
    · simp [e, h, Ne.symm h, hsymm x y]
  have hside (x : α) (hx : x ∈ side) : x ∈ s ∧ x ≠ v ∧ edge v x = c := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1, he⟩
  rcases four_or_three he_symm (fun x => by simp [e]) (s := side) hc with h | h
  · obtain ⟨t, ht, hct, hh⟩ := h
    have hvt : v ∉ t := fun h => (hside _ (ht h)).2.1 rfl
    refine ⟨insert v t, ?_, by simp [hvt, hct], ⟨c, ?_⟩⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv
      · exact (hside _ (ht ha)).1
    · apply InColor.insert_vertex hsymm
      · intro a ha b hb hab
        have he := hh a ha b hb hab
        simpa [e, hab] using he
      · exact fun a ha => (hside _ (ht ha)).2.2
  · obtain ⟨t, ht, hct, hh⟩ := h
    refine ⟨t, fun x hx => (hside _ (ht hx)).1, hct, ⟨!c, ?_⟩⟩
    intro a ha b hb hab
    have he := hh a ha b hb hab
    change (if a = b then false else edge a b == c) = false at he
    simp only [hab, ite_false] at he
    cases c <;> cases h : edge a b <;> simp_all

end SmallCover
