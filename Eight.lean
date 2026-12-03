import SmallCover
import EightCertificate
import Mathlib.Data.Fintype.EquivFin

namespace SmallCover

private def Triangle (edge : Fin 8 → Fin 8 → Bool) (a b c : Fin 8) : Prop :=
  (edge a b = true ∧ edge a c = true ∧ edge b c = true) ∨
    (edge a b ≠ true ∧ edge a c ≠ true ∧ edge b c ≠ true)

private theorem triangle_or_rejected_false (edge : Fin 8 → Fin 8 → Bool) (a b c : Fin 8)
    (h : edge a b ≠ true ∧ edge a c ≠ true ∧ edge b c ≠ true ∧ ¬ Triangle edge a b c) :
    False := h.2.2.2 (Or.inr ⟨h.1, h.2.1, h.2.2.1⟩)

private theorem triangle_or_rejected_true (edge : Fin 8 → Fin 8 → Bool) (a b c : Fin 8)
    (h : edge a b = true ∧ edge a c = true ∧ edge b c = true ∧ ¬ Triangle edge a b c) :
    False := h.2.2.2 (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩)

private theorem triplet_homogeneous (edge : Fin 8 → Fin 8 → Bool)
    (hsymm : ∀ x y, edge x y = edge y x) (a b c : Fin 8) (h : Triangle edge a b c) :
    Homogeneous edge {a, b, c} := by
  have const (k : Bool) (hab : edge a b = k) (hac : edge a c = k) (hbc : edge b c = k) :
      Homogeneous edge {a, b, c} := by
    refine ⟨k, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact (hsymm _ _).trans hab
    · exact (hxy rfl).elim
    · exact hbc
    · exact (hsymm _ _).trans hac
    · exact (hsymm _ _).trans hbc
    · exact (hxy rfl).elim
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, hac, hbc⟩
  · exact const true hab hac hbc
  · exact const false (Bool.eq_false_of_not_eq_true hab) (Bool.eq_false_of_not_eq_true hac)
      (Bool.eq_false_of_not_eq_true hbc)

private theorem cover_from_pair (edge : Fin 8 → Fin 8 → Bool)
    (hsymm : ∀ x y, edge x y = edge y x) (a b c d e f : Fin 8)
    (hsmall : ((Finset.univ \ {a, b, c}) \ {d, e, f} : Finset (Fin 8)).card ≤ 2)
    (h : Triangle edge a b c ∧ Triangle edge d e f) :
    Covers edge Finset.univ 3 :=
  Covers.add_class (triplet_homogeneous edge hsymm a b c h.1)
    (Covers.add_class (triplet_homogeneous edge hsymm d e f h.2)
      (Covers.of_homogeneous (Homogeneous.of_card_le_two hsymm hsmall)))

open Lean Elab Term Meta

private def choose (k : Nat) (xs : List Nat) : List (List Nat) :=
  match k, xs with
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

private def triangleLists : Array (List Nat) := (choose 3 (List.range 8)).toArray

private def separateTriangles : Array (List Nat × List Nat) := Id.run do
  let mut ps := #[]
  for (left, i) in triangleLists.toList.zipIdx do
    for (right, j) in triangleLists.toList.zipIdx do
      if i < j && left.all (fun v => !right.contains v) then
        ps := ps.push (left, right)
  return ps

private def vertex (i : Nat) : MetaM Expr := do
  let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 8])
  return mkApp3 (mkConst ``Fin.mk) (mkNatLit 8) (mkNatLit i) hi

private def specialize (edge : Expr) : MetaM Expr := do
  let mut proof := Lean.mkConst ``eight_refutation
  for es in choose 2 (List.range 8) do
    let a ← vertex es[0]!
    let b ← vertex es[1]!
    proof := mkApp proof (← mkEq (mkApp2 edge a b) (mkConst ``Bool.true))
  for ts in triangleLists do
    let a ← vertex ts[0]!
    let b ← vertex ts[1]!
    let c ← vertex ts[2]!
    proof := mkApp proof (mkApp4 (mkConst ``Triangle) edge a b c)
  return proof

private def leafProof (edge hsymm target h : Expr) (i : Nat) : MetaM Expr := do
  let offset := 2 * triangleLists.size
  if i < offset then
    let ts := triangleLists[i / 2]!
    let a ← vertex ts[0]!
    let b ← vertex ts[1]!
    let c ← vertex ts[2]!
    let helper := if i % 2 = 0 then ``triangle_or_rejected_false else ``triangle_or_rejected_true
    let impossible := mkApp5 (mkConst helper) edge a b c h
    return mkApp2 (mkConst ``False.elim [0]) target impossible
  else
    let ⟨left, right⟩ := separateTriangles[i - offset]!
    let mut args := #[edge, hsymm]
    for v in left ++ right do
      args := args.push (← vertex v)
    let finish := mkAppN (mkConst ``cover_from_pair) args
    let small ← mkDecideProof (← inferType finish).bindingDomain!
    return mkApp2 finish small h

private partial def caseProof (edge hsymm target h : Expr) (start stop : Nat) : MetaM Expr := do
  if stop = start + 1 then
    leafProof edge hsymm target h start
  else
    let ht ← inferType h
    let left := ht.appFn!.appArg!
    let right := ht.appArg!
    let mid := start + (stop - start) / 2
    let hl ← withLocalDeclD `leftCase left fun hl => do
      mkLambdaFVars #[hl] (← caseProof edge hsymm target hl start mid)
    let hr ← withLocalDeclD `rightCase right fun hr => do
      mkLambdaFVars #[hr] (← caseProof edge hsymm target hr mid stop)
    return mkApp6 (mkConst ``Or.elim) left right target h hl hr

syntax "eightColoring(" term ", " term ")" : term

elab_rules : term
  | `(eightColoring($e, $h)) => do
    let edge ← elabTerm e none
    let hsymm ← elabTerm h none
    let verticesTerm ← elabTerm (← `((Finset.univ : Finset (Fin 8)))) none
    let target ← mkAppM ``Covers #[edge, verticesTerm, mkNatLit 3]
    let proof ← specialize edge
    caseProof edge hsymm target proof 0 (2 * triangleLists.size + separateTriangles.size)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem eight_cover_three (edge : Fin 8 → Fin 8 → Bool)
    (hsymm : ∀ x y, edge x y = edge y x) : Covers edge Finset.univ 3 :=
  eightColoring(edge, hsymm)

end SmallCover
