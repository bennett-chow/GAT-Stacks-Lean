/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLiftLog

/-! # Regular heat sublevels from the moving integral bound -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Use the same proper logarithm and open on every slab.
The moving-volume integral cost on the open suffices here. -/
def nativeDiscHeatLevelsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (L : M → ℝ) (T : ℝ),
    nativeProperLog (E := E) W L → nativeUniformOpenLog S 0 T W →
    (∀ g : SmoothRiemannianMetric II M,
      (∀ᵐ x ∂riemannianVolumeMeasure II M g, x ∈ W) ∧
      (CanonicalKahlerPotential.IsKahler g → ∀ x ∈ W, ∀ u, 0 ≤ hermitianHessian g L x u u)) →
    let g := S.family.metric
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    ∀ s b : ℝ, 0 < s → s < b → b < T →
      slabAction S s (b - s) (fun t x => metricScalarAt (g t) x ^ 2 / 2 +
        tensorSq (g t) (ricciBilinear (g t)) x) → nativeSublevelGeometry S s b

/-- Choose the regular domains before the elapsed time. The integral
budget on the fixed open handles its boundary independently. -/
theorem native_disc_heat_levels {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscHeatLevelsContract S := by
  intro W L T hp hcost hw g hg
  obtain ⟨ρ, l, hu, hρ, _, hlev⟩ := native_regular_log (E := E) W L hp
  obtain ⟨F, K, hf, hcomp, hΔ⟩ := hcost
  intro s b hs _ hb ha
  have htime (r) (hr : r ∈ Icc 0 (b - s)) : s + r ∈ Ioo 0 T :=
    ⟨by linarith only [hs, hr.1], by linarith only [hb, hr.2]⟩
  have hlog : nativeOpenLogSlab S W b (b - s) := by
    refine ⟨F, K, hf, hcomp, ?_⟩
    intro r hr
    rw [sub_sub_cancel]
    exact hΔ (s + r) (htime r hr)
  have hm : volume.restrict (Ioo 0 (b - s)) ≤ timeMeasure (b - s) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  refine ⟨fun t ht => hg t ⟨hs.trans ht.1, ht.2.trans hb⟩, ha.2.mono_measure hm,
    ρ, l, W, hu, hlog, hρ, ?_⟩
  filter_upwards [ae_mono hm ha.1, ae_restrict_mem measurableSet_Ioo] with r hi hr
  obtain ⟨hx, hsign⟩ := hw (g (s + r))
  exact ⟨hi, hlev _ (hsign (hg _ (htime r (Ioo_subset_Icc_self hr)))), hx⟩

end DifferentialGeometry.PDE.RicciFlow
end
