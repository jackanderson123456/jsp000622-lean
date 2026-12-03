import Upper
import FrontierWitness

namespace SmallCover

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The Boolean adjacency functions of finite simple graphs. -/
def SimpleEdge (edge : α → α → Bool) : Prop :=
  (∀ x y, edge x y = edge y x) ∧ ∀ x, edge x x = false

/-- Every graph of the given order admits such a partition. -/
def UniformCover (n k : ℕ) : Prop :=
  ∀ edge : Fin n → Fin n → Bool, SimpleEdge edge → Covers edge Finset.univ k

/-- This order has a uniform upper bound and a witness attaining it. -/
def ExactValue (n k : ℕ) : Prop :=
  UniformCover n k ∧
    ∃ edge : Fin n → Fin n → Bool, SimpleEdge edge ∧ ¬ Covers edge Finset.univ (k - 1)

private noncomputable def extendVertex (e : α ↪ β) (base : α) (v : β) : α := by
  classical
  exact if h : ∃ x, e x = v then Classical.choose h else base

@[simp] private theorem extendVertex_emb (e : α ↪ β) (base x : α) :
    extendVertex e base (e x) = x := by
  classical
  rw [extendVertex, dif_pos ⟨x, rfl⟩]
  exact e.injective (Classical.choose_spec (show ∃ y, e y = e x from ⟨x, rfl⟩))

private noncomputable def extendEdge (edge : α → α → Bool) (e : α ↪ β) (base : α)
    (x y : β) : Bool :=
  edge (extendVertex e base x) (extendVertex e base y)

private theorem extendEdge_simple {edge : α → α → Bool} (h : SimpleEdge edge)
    (e : α ↪ β) (base : α) : SimpleEdge (extendEdge edge e base) :=
  ⟨fun _ _ => h.1 _ _, fun _ => h.2 _⟩

private theorem Covers.comap_full [Fintype α] [Fintype β] {edge : β → β → Bool}
    {k : ℕ} (h : Covers edge Finset.univ k) (e : α ↪ β) :
    Covers (fun x y => edge (e x) (e y)) Finset.univ k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ∘ e, ?_⟩
  intro i
  obtain ⟨c, hc⟩ := hf i
  refine ⟨c, ?_⟩
  intro x hx y hy hxy
  apply hc
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · exact fun he => hxy (e.injective he)

private theorem Covers.restrict_extension [Fintype α] [Fintype β]
    {edge : α → α → Bool} (e : α ↪ β) (base : α) {k : ℕ}
    (h : Covers (extendEdge edge e base) Finset.univ k) : Covers edge Finset.univ k := by
  simpa only [extendEdge, extendVertex_emb] using h.comap_full e

theorem covers_small_sets (h20 : UniformCover 20 6) {edge : α → α → Bool}
    (h : SimpleEdge edge) (s : Finset α) (hs : s.card ≤ 20) : Covers edge s 6 := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    let e : ↑s ↪ Fin 20 :=
      (Fintype.equivFin ↑s).toEmbedding.trans (Fin.castLEEmb (by simpa using hs))
    let edge' (x y : ↑s) := edge x.val y.val
    have hv : SimpleEdge edge' := ⟨fun _ _ => h.1 _ _, fun _ => h.2 _⟩
    obtain ⟨f, hf⟩ := Covers.restrict_extension e ⟨a, ha⟩
      (h20 _ (extendEdge_simple hv e ⟨a, ha⟩))
    refine ⟨fun x => if hxs : x ∈ s then f ⟨x, hxs⟩ else 0, ?_⟩
    intro i
    obtain ⟨c, hc⟩ := hf i
    refine ⟨c, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hxs, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hyi⟩ := Finset.mem_filter.mp hy
    simp only [dif_pos hxs] at hxi
    simp only [dif_pos hys] at hyi
    exact hc ⟨x, hxs⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
      ⟨y, hys⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
      (fun h => hxy (congrArg Subtype.val h))
  · refine ⟨fun _ => 0, fun _ => ⟨false, ?_⟩⟩
    intro x hx
    exact (he ⟨x, (Finset.mem_filter.mp hx).1⟩).elim

theorem larger_witness [Fintype α] {edge : α → α → Bool}
    (h : SimpleEdge edge) (base : α) {k n : ℕ} (hn : Fintype.card α ≤ n)
    (hl : ¬ Covers edge Finset.univ k) :
    ∃ E : Fin n → Fin n → Bool, SimpleEdge E ∧ ¬ Covers E Finset.univ k := by
  let e := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb hn)
  exact ⟨extendEdge edge e base, extendEdge_simple h e base,
    fun hc => hl (Covers.restrict_extension e base hc)⟩

/-- The values at 21 through 24, using the previously published bound at 20. -/
theorem exact_twentyone_to_twentyfour (h20 : UniformCover 20 6) {n : ℕ}
    (hlo : 21 ≤ n) (hhi : n ≤ 24) : ExactValue n 7 := by
  constructor
  · intro edge he
    exact twentyone_to_twentyfour_cover_seven he.1 (covers_small_sets h20 he)
      (by simpa using hlo) (by simpa using hhi)
  · exact larger_witness ⟨witnessEdge_symm, witnessEdge_loopless⟩ (Sum.inl 0)
      (by simpa [Witness21] using hlo) witness_no_six

/-- The values at 25 through 28, using the previously published bound at 20. -/
theorem exact_twentyfive_to_twentyeight (h20 : UniformCover 20 6) {n : ℕ}
    (hlo : 25 ≤ n) (hhi : n ≤ 28) : ExactValue n 8 := by
  constructor
  · intro edge he
    exact twentyfive_to_twentyeight_cover_eight he.1 (covers_small_sets h20 he)
      (by simpa using hlo) (by simpa using hhi)
  · exact larger_witness ⟨frontierEdge_symm, frontierEdge_loopless⟩ (0, 0)
      (by simpa [Witness25] using hlo) frontier_no_seven

end SmallCover
