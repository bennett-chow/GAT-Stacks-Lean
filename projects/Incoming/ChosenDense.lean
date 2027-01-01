/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import ChosenMetric

/-! # The metric completion gives ordinary density of the chosen labels -/

noncomputable section

open Metric GromovHausdorff CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

variable {M M' : Scheme.{0}}
variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

local notation "IC" => 𝓘(ℂ, F)

/-- The very same homeomorphism that labels the completed metric
shows that the ordinary target labels are dense. -/
theorem chosen_label_dense {T τ : ℝ} {hτ : τ ∈ Ioo 0 T} {g : ℝ → SmoothRiemannianMetric II V}
    {p : V → Y} {πC : Y → N} {q : W → N} {j : W → V}
    {S : Set N} {X : Type} [MetricSpace X] {i : S → X} (hi : DenseRange i)
    (h : ChosenHeat hτ g p πC q j i Subtype.val) : Dense S := by
  obtain ⟨_, _, e, he, _⟩ := h
  have hm : DenseRange (e ∘ i) := e.surjective.denseRange.comp hi e.continuous
  rw [show e ∘ i = Subtype.val from funext he] at hm
  have hS : Set.range (Subtype.val : S → N) = S := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact hS ▸ (show Dense (Set.range (Subtype.val : S → N)) from hm)

end MMPCheck
end
