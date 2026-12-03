import Witness
import Mathlib.Data.Fintype.Prod

namespace SmallCover

open scoped BigOperators

abbrev Witness25 := Fin 5 × Fin 5

/-- The lexicographic product of two five-cycles. -/
def frontierEdge (x y : Witness25) : Bool :=
  if x.1 = y.1 then cycleEdge x.2 y.2 else cycleEdge x.1 y.1

theorem frontierEdge_symm : ∀ x y, frontierEdge x y = frontierEdge y x := by decide

theorem frontierEdge_loopless : ∀ x, frontierEdge x x = false := by decide

private def block (b : Fin 5) : Finset Witness25 :=
  Finset.univ.filter fun x => x.1 = b

private theorem block_size : ∀ b : Fin 5, (block b).card = 5 := by decide

private theorem cycle_check :
    ∀ t ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ¬ Homogeneous cycleEdge t := by decide

private theorem class_in_block {s : Finset Witness25}
    (hs : Homogeneous frontierEdge s) (b : Fin 5) (hsub : s ⊆ block b) : s.card ≤ 2 := by
  have hp (x : Witness25) (hx : x ∈ s) : x.1 = b :=
    (Finset.mem_filter.mp (hsub hx)).2
  have hi : (s.image Prod.snd).card = s.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy =>
      Prod.ext ((hp x hx).trans (hp y hy).symm) hxy)
  rw [← hi]
  apply Nat.le_of_lt_succ
  apply card_lt_of_small_check cycle_check
  exact hs.image Prod.snd fun x hx y hy _ => by
    simp [frontierEdge, hp x hx, hp y hy]

/-- Each of the five blocks meets at least three classes and each class meets at most two blocks. -/
theorem frontier_no_seven : ¬ Covers frontierEdge (Finset.univ : Finset Witness25) 7 := by
  rintro ⟨f, hf⟩
  let cols (b : Fin 5) : Finset (Fin 7) := (block b).image f
  let supp (i : Fin 7) : Finset (Fin 5) :=
    (Finset.univ.filter (fun x : Witness25 => f x = i)).image Prod.fst
  have hcols (b : Fin 5) : 3 ≤ (cols b).card := by
    have hbound : (block b).card ≤ (cols b).card * 2 := by
      rw [Finset.card_eq_sum_card_image f (block b)]
      calc
        _ ≤ ∑ _i ∈ cols b, 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply class_in_block _ b (Finset.filter_subset _ _)
          exact (hf i).mono fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        _ = _ := by simp
    rw [block_size] at hbound
    omega
  have hsupp (i : Fin 7) : (supp i).card ≤ 2 := by
    apply Nat.le_of_lt_succ
    refine card_lt_of_small_check cycle_check ((hf i).image Prod.fst ?_)
    intro x _ y _ hxy
    simp [frontierEdge, hxy]
  have hmem (b : Fin 5) (i : Fin 7) : i ∈ cols b ↔ b ∈ supp i := by
    simp only [cols, supp, block, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact exists_congr fun _ => and_comm
  have hsum (b : Fin 5) : ∑ i : Fin 7, (if i ∈ cols b then 1 else 0) = (cols b).card := by
    rw [← Finset.sum_filter]
    simp
  have hsum' (i : Fin 7) : ∑ b : Fin 5, (if b ∈ supp i then 1 else 0) = (supp i).card := by
    rw [← Finset.sum_filter]
    simp
  have htotal : (∑ b : Fin 5, (cols b).card) = ∑ i : Fin 7, (supp i).card := by
    calc
      _ = ∑ b : Fin 5, ∑ i : Fin 7, (if b ∈ supp i then 1 else 0) := by
        simp_rw [← hsum, hmem]
      _ = ∑ i : Fin 7, ∑ b : Fin 5, (if b ∈ supp i then 1 else 0) := Finset.sum_comm
      _ = _ := by simp_rw [hsum']
  have hlow := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun b _ => hcols b)
  have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) (fun i _ => hsupp i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hlow hhigh
  omega

end SmallCover
