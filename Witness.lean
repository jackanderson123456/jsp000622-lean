import SmallCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

namespace SmallCover

open scoped BigOperators

def paleyEdge (i j : Fin 17) : Bool :=
  [1, 2, 4, 8, 9, 13, 15, 16].contains ((17 + i.val - j.val) % 17)

def cycleEdge (i j : Fin 5) : Bool :=
  [1, 4].contains ((5 + i.val - j.val) % 5)

private def shift (a x : Fin 17) : Fin 17 :=
  ⟨(17 + x.val - a.val) % 17, Nat.mod_lt _ (by decide)⟩

private theorem shift_self (a : Fin 17) : shift a a = 0 := by
  apply Fin.ext
  dsimp [shift]
  omega

private theorem shift_injective (a : Fin 17) : Function.Injective (shift a) := by
  intro x y h
  have hval := congrArg Fin.val h
  dsimp [shift] at hval
  apply Fin.ext
  omega

private theorem shift_edge (a x y : Fin 17) :
    paleyEdge (shift a x) (shift a y) = paleyEdge x y := by
  unfold paleyEdge
  congr 1
  dsimp [shift]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem paley_at_zero (b : Fin 17) : ∀ c d : Fin 17,
    0 ≠ b → 0 ≠ c → 0 ≠ d → b ≠ c → b ≠ d → c ≠ d →
    paleyEdge 0 c = paleyEdge 0 b → paleyEdge 0 d = paleyEdge 0 b →
    paleyEdge b c = paleyEdge 0 b → paleyEdge b d = paleyEdge 0 b →
    paleyEdge c d = paleyEdge 0 b → False := by
  fin_cases b <;> decide

theorem paley_four_check :
    ∀ t ∈ (Finset.univ : Finset (Fin 17)).powersetCard 4, ¬ Homogeneous paleyEdge t := by
  intro t ht h
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
    Finset.card_eq_four.mp (Finset.mem_powersetCard.mp ht).2
  have nec : ∀ {x y}, x ≠ y → shift a x ≠ shift a y :=
    fun hn he => hn (shift_injective a he)
  obtain ⟨color, hcolor⟩ := h
  have edgeColor (x y : Fin 17) (hx : x ∈ ({a,b,c,d} : Finset (Fin 17)))
      (hy : y ∈ ({a,b,c,d} : Finset (Fin 17))) (hxy : x ≠ y) :
      paleyEdge (shift a x) (shift a y) = color :=
    (shift_edge a x y).trans (hcolor x hx y hy hxy)
  have ea : paleyEdge 0 (shift a b) = color := by
    simpa [shift_self] using edgeColor a b (by simp) (by simp) hab
  have ec : paleyEdge 0 (shift a c) = color := by
    simpa [shift_self] using edgeColor a c (by simp) (by simp) hac
  have ed : paleyEdge 0 (shift a d) = color := by
    simpa [shift_self] using edgeColor a d (by simp) (by simp) had
  have ne0 (x : Fin 17) (hx : a ≠ x) : 0 ≠ shift a x := by
    simpa [shift_self] using nec hx
  exact paley_at_zero (shift a b) (shift a c) (shift a d)
    (ne0 b hab) (ne0 c hac) (ne0 d had) (nec hbc) (nec hbd) (nec hcd)
    (ec.trans ea.symm) (ed.trans ea.symm)
    ((edgeColor b c (by simp) (by simp) hbc).trans ea.symm)
    ((edgeColor b d (by simp) (by simp) hbd).trans ea.symm)
    ((edgeColor c d (by simp) (by simp) hcd).trans ea.symm)

private theorem cycle_three_check :
    ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ¬ Homogeneous cycleEdge t := by
  decide

abbrev Witness21 := Fin 5 ⊕ Fin 16

def project : Witness21 → Fin 17
  | Sum.inl _ => 0
  | Sum.inr i => i.succ

private def rim : Witness21 → Fin 5
  | Sum.inl i => i
  | Sum.inr _ => 0

def witnessEdge (x y : Witness21) : Bool :=
  match x, y with
  | Sum.inl i, Sum.inl j => cycleEdge i j
  | _, _ => paleyEdge (project x) (project y)

theorem witnessEdge_symm : ∀ x y, witnessEdge x y = witnessEdge y x := by decide

theorem witnessEdge_loopless : ∀ x, witnessEdge x x = false := by decide

def replacement : Finset Witness21 := Finset.univ.image Sum.inl

@[simp] private theorem inl_mem_replacement (i : Fin 5) :
    Sum.inl i ∈ replacement := by
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

@[simp] private theorem inr_not_mem_replacement (i : Fin 16) :
    Sum.inr i ∉ replacement := by
  simp [replacement]

private theorem replacement_card : replacement.card = 5 := by
  rw [replacement, Finset.card_image_of_injective _ Sum.inl_injective]
  simp

private theorem project_bound {s : Finset Witness21} (hs : Homogeneous witnessEdge s) :
    (s.image project).card ≤ 3 := by
  apply Nat.le_of_lt_succ
  refine card_lt_of_small_check paley_four_check (hs.image project ?_)
  intro x _ y _ hxy
  cases x <;> cases y <;> first | rfl | exact (hxy rfl).elim

private theorem rim_bound {s : Finset Witness21} (hs : Homogeneous witnessEdge s) :
    (s ∩ replacement).card ≤ 2 := by
  have hsub : Homogeneous witnessEdge (s ∩ replacement) :=
    hs.mono (Finset.inter_subset_left)
  have hproject : Homogeneous cycleEdge ((s ∩ replacement).image rim) := by
    apply hsub.image
    intro x hx y hy _
    have hx' := (Finset.mem_inter.mp hx).2
    have hy' := (Finset.mem_inter.mp hy).2
    cases x <;> cases y <;> simp_all [witnessEdge, rim]
  have hcard : ((s ∩ replacement).image rim).card = (s ∩ replacement).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := (Finset.mem_inter.mp hx).2
    have hy' := (Finset.mem_inter.mp hy).2
    cases x <;> cases y <;> simp_all [rim]
  rw [← hcard]
  exact Nat.le_of_lt_succ (card_lt_of_small_check cycle_three_check hproject)

private theorem nonreplacement_image_card (s : Finset Witness21) :
    ((s \ replacement).image project).card = (s \ replacement).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hx' := (Finset.mem_sdiff.mp hx).2
  have hy' := (Finset.mem_sdiff.mp hy).2
  cases x <;> cases y <;> simp_all [project]

private theorem nonreplacement_nonzero (s : Finset Witness21) :
    0 ∉ (s \ replacement).image project := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
  have hx' := (Finset.mem_sdiff.mp hx).2
  cases x <;> simp_all [project]

theorem witness_class_bound {s : Finset Witness21} (hs : Homogeneous witnessEdge s) :
    2 * s.card ≤ 6 + (s ∩ replacement).card := by
  have hsum := Finset.card_sdiff_add_card_inter s replacement
  have hp := project_bound hs
  have hr := rim_bound hs
  have hnon := nonreplacement_image_card s
  by_cases he : (s ∩ replacement).Nonempty
  · obtain ⟨x, hx⟩ := he
    have hx' := (Finset.mem_inter.mp hx).2
    have hx0 : project x = 0 := by cases x <;> simp_all [project]
    have h0 : 0 ∈ s.image project :=
      hx0 ▸ Finset.mem_image_of_mem project (Finset.mem_inter.mp hx).1
    have hincl : insert 0 ((s \ replacement).image project) ⊆ s.image project := by
      apply Finset.insert_subset_iff.mpr
      exact ⟨h0, Finset.image_subset_image Finset.sdiff_subset⟩
    have hcard := Finset.card_le_card hincl
    rw [Finset.card_insert_of_notMem (nonreplacement_nonzero s), hnon] at hcard
    omega
  · have hcr : (s ∩ replacement).card = 0 := by
      rwa [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
    have hcard := Finset.card_le_card
      (Finset.image_subset_image (Finset.sdiff_subset : s \ replacement ⊆ s)
        (f := project))
    rw [hnon] at hcard
    omega

theorem witness_no_six :
    ¬ Covers witnessEdge (Finset.univ : Finset Witness21) 6 := by
  intro h
  obtain ⟨f, hf⟩ := h
  let fiber (j : Fin 6) := Finset.univ.filter fun x : Witness21 => f x = j
  have hp : (∑ j : Fin 6, (fiber j).card) = 21 := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset Witness21)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
  have hr : (∑ j : Fin 6, (fiber j ∩ replacement).card) = 5 := by
    have hset (j : Fin 6) : fiber j ∩ replacement = replacement.filter (fun x => f x = j) := by
      ext x
      simp [fiber, and_comm]
    simp_rw [hset]
    rw [← replacement_card]
    exact (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := replacement) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hsum : (∑ j : Fin 6, 2 * (fiber j).card) ≤
      ∑ j : Fin 6, (6 + (fiber j ∩ replacement).card) :=
    Finset.sum_le_sum (fun j _ => witness_class_bound (hf j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hp, hr] at hsum
  simp at hsum

end SmallCover
