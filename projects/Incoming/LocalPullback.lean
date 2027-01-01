/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of local Cartier equations and pullback orders.
-/
import PrincipalUnits

/-! # Pullback orders independent of the choice of cover

Use all open sets with valid local equations as a single cover. Normality
makes the ratios units on overlaps, including at centers of codimension
greater than one.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M]

/-- A local equation at x prescribes the orders at all codimension-one
points in a neighborhood of x. -/
def LocalEquation (v : X → ℤ) (x : X) (d : X.functionField) : Prop :=
  d ≠ 0 ∧ ∃ U : X.Opens, x ∈ U ∧
    ∀ y ∈ U, Order.coheight y = 1 → Scheme.ord d y = v y

/-- Select a chart and an equation at each scheme point. -/
theorem local_equation_cover (v : X → ℤ) (h : ∀ x : X, ∃ d, LocalEquation v x d) :
    ∃ (U : X → X.Opens) (d : X → X.functionField), (∀ x, x ∈ U x) ∧ (∀ x, d x ≠ 0) ∧
      ∀ x, ∀ y ∈ U x, Order.coheight y = 1 → Scheme.ord (d x) y = v y := by
  have charts (x : X) : ∃ (U : X.Opens) (d : X.functionField), x ∈ U ∧ d ≠ 0 ∧
      ∀ y ∈ U, Order.coheight y = 1 → Scheme.ord d y = v y := by
    obtain ⟨d, hd, U, hx, ho⟩ := h x
    exact ⟨U, d, hx, hd, ho⟩
  choose U d hc using charts
  exact ⟨U, d, fun x => (hc x).1, fun x => (hc x).2.1, fun x => (hc x).2.2⟩

/-- The coefficient at y is computed upstairs using any local equation
at its image. -/
def PullbackOrders (p : M ⟶ X) (e : X.functionField ≃+* M.functionField)
    (v : X → ℤ) (P : AlgebraicCycle M ℤ) : Prop :=
  P.IsWeilDivisor ∧ ∀ y : M, ∀ d, LocalEquation v (p y) d → P y = Scheme.ord (e d) y

/-- All local equations yield the same pullback Weil divisor. -/
theorem local_pullback [CompactSpace X] [CompactSpace M] (p : M ⟶ X)
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (h : ∀ x : X, ∃ d, LocalEquation v x d) :
    ∃! P : AlgebraicCycle M ℤ, PullbackOrders p e v P := by
  let J := {a : X.Opens × X.functionField // a.2 ≠ 0 ∧
    ∀ y ∈ a.1, Order.coheight y = 1 → Scheme.ord a.2 y = v y}
  let U : J → X.Opens := fun j => j.val.1
  let d : J → X.functionField := fun j => j.val.2
  have cover (x : X) : ∃ j, x ∈ U j := by
    obtain ⟨f, hf, V, hx, ho⟩ := h x
    exact ⟨⟨(V, f), hf, ho⟩, hx⟩
  have hd (j : J) : d j ≠ 0 := j.property.1
  have ht := principal_units hn U d hd v (fun j => j.property.2)
  obtain ⟨P, ⟨hp, ho⟩, hu⟩ := cartier_pullback_cycle p e he U d cover hd ht
  refine ⟨P, ⟨hp, ?_⟩, ?_⟩
  · rintro y f ⟨hf, V, hy, hv⟩
    exact ho ⟨(V, f), hf, hv⟩ y hy
  · intro D hD
    exact hu D ⟨hD.1, fun j y hy =>
      hD.2 y (d j) ⟨hd j, U j, hy, j.property.2⟩⟩

end MMPCheck.Projective
end
