import Eight
import Prize

namespace SmallCover

variable {α : Type*} [DecidableEq α] {edge : α → α → Bool}

private theorem cover_eight_subset (hsymm : ∀ x y, edge x y = edge y x)
    {s : Finset α} (hs : s.card = 8) : Covers edge s 3 := by
  classical
  let e := Fintype.equivFinOfCardEq (α := ↑s) (by simpa using hs)
  let localEdge (x y : Fin 8) := edge (e.symm x).val (e.symm y).val
  obtain ⟨f, hf⟩ := eight_cover_three localEdge (fun x y => hsymm _ _)
  refine ⟨fun x => if hx : x ∈ s then f (e ⟨x, hx⟩) else 0, ?_⟩
  intro i
  obtain ⟨c, hc⟩ := hf i
  refine ⟨c, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hx', hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hyi⟩ := Finset.mem_filter.mp hy
  simp only [dite_eq_left hx'] at hxi
  simp only [dite_eq_left hy'] at hyi
  have hneq : e ⟨x, hx'⟩ ≠ e ⟨y, hy'⟩ :=
    fun h => hxy (congrArg Subtype.val (e.injective h))
  simpa [localEdge] using
    hc (e ⟨x, hx'⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
      (e ⟨y, hy'⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩) hneq

private theorem add_three_vertices (hsymm : ∀ x y, edge x y = edge y x)
    {n k : ℕ} (hn : 3 ≤ n) (cover : ∀ t : Finset α, t.card = n → Covers edge t k)
    {s : Finset α} (hs : s.card = n + 3) : Covers edge s (k + 1) := by
  obtain ⟨t, ht, hc, hm⟩ := three_of_six hsymm (s := s) (by omega)
  apply Covers.add_class hm
  apply cover
  rw [Finset.card_sdiff_of_subset ht, hs, hc]
  omega

private theorem add_four_vertices (hsymm : ∀ x y, edge x y = edge y x)
    {n k : ℕ} (hn : 14 ≤ n) (cover : ∀ t : Finset α, t.card = n → Covers edge t k)
    {s : Finset α} (hs : s.card = n + 4) : Covers edge s (k + 1) := by
  obtain ⟨t, ht, hc, hm⟩ := four_of_eighteen hsymm (s := s) (by omega)
  apply Covers.add_class hm
  apply cover
  rw [Finset.card_sdiff_of_subset ht, hs, hc]
  omega

private theorem cover_fourteen (hsymm : ∀ x y, edge x y = edge y x)
    {s : Finset α} (hs : s.card = 14) : Covers edge s 5 :=
  add_three_vertices hsymm (n := 11) (by decide)
    (fun _ => add_three_vertices hsymm (n := 8) (by decide) (fun _ => cover_eight_subset hsymm)) hs

theorem cover_twentyone (hsymm : ∀ x y, edge x y = edge y x)
    {s : Finset α} (hs : s.card = 21) : Covers edge s 7 :=
  add_four_vertices hsymm (n := 17) (by decide)
    (fun _ => add_three_vertices hsymm (n := 14) (by decide) (fun _ => cover_fourteen hsymm)) hs

theorem cover_twentytwo (hsymm : ∀ x y, edge x y = edge y x)
    {s : Finset α} (hs : s.card = 22) : Covers edge s 7 :=
  add_four_vertices hsymm (n := 18) (by decide)
    (fun _ => add_four_vertices hsymm (n := 14) (by decide) (fun _ => cover_fourteen hsymm)) hs

theorem exact_twentyone : ExactValue 21 7 :=
  ⟨fun _ he => cover_twentyone he.1 (by simp),
    larger_witness ⟨witnessEdge_symm, witnessEdge_loopless⟩ (Sum.inl 0)
      (by decide) witness_no_six⟩

theorem exact_twentytwo : ExactValue 22 7 :=
  ⟨fun _ he => cover_twentytwo he.1 (by simp),
    larger_witness ⟨witnessEdge_symm, witnessEdge_loopless⟩ (Sum.inl 0)
      (by decide) witness_no_six⟩

theorem exact_twentyfive : ExactValue 25 8 :=
  ⟨fun _ he =>
    add_four_vertices he.1 (n := 21) (by decide) (fun _ => cover_twentyone he.1) (by simp),
    larger_witness ⟨frontierEdge_symm, frontierEdge_loopless⟩ (0, 0)
      (by decide) frontier_no_seven⟩

theorem exact_twentysix : ExactValue 26 8 :=
  ⟨fun _ he =>
    add_four_vertices he.1 (n := 22) (by decide) (fun _ => cover_twentytwo he.1) (by simp),
    larger_witness ⟨frontierEdge_symm, frontierEdge_loopless⟩ (0, 0)
      (by decide) frontier_no_seven⟩

end SmallCover
