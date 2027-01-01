/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.RicciFlatShrinkerFour
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSolitonTensor

/-! # Flatness of scalar-flat original shrinking comparison charts in dimension four -/
noncomputable section
open Set Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
namespace BryantBlueprint
universe u v
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}

/-- A scalar-flat time slice of a four-dimensional original comparison chart of the
entropy-flat tangent is flat everywhere, including critical points of the measured
shrinker potential. The chart may be incomplete or disconnected. -/
theorem EntropyFlatTangent.flat_on_scalarFlat_regular_chart
    (E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) (hd : K.lim.dim = 4)
    (hR : ∀ x, metricScalarAt (K.lim.metric t) x = 0) :
    ∀ x, metricRm04At (K.lim.metric t) x = 0 := by
  obtain ⟨_, hs⟩ := E.gradientRicciSoliton_on_regular_chart B hρ hS K ht ht₀
  exact RicciFlow.Geometry.Curvature.metricRm04At_eq_zero_of_scalarFlat_soliton
    (K.lim.metric t) (by simpa using hd) (one_div_ne_zero (neg_ne_zero.mpr ht₀.ne)) hs hR

end BryantBlueprint
