/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzReaction

/-! # Logarithmic heat geometry from the actual trace -/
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

/-- Combine the pointwise comparison with moving curvature action.
The proper logarithm and the full-measure open precede the slab. -/
def nativeDiscLogGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (L : M → ℝ) (Q : ℝ → M → ℝ) (T V : ℝ),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    nativeProperLog (E := E) W L →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    (∀ t ∈ Ioo 0 T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    (∀ t ∈ Ioo 0 T, (∀ᵐ x ∂μ t, x ∈ W) ∧
      ∀ x ∈ W, 4 * Q t x = laplacian (LeviCivita (g t)) (g t) L x ∧
        ∀ v, 0 ≤ hermitianHessian (g t) L x v v) →
    ∀ s b : ℝ, 0 < s → s < b → b < T →
      slabAction S s (b - s) (fun t x => metricScalarAt (g t) x ^ 2 / 2 +
        tensorSq (g t) (ricciBilinear (g t)) x) →
      ∀ Z : ℝ, 0 ≤ Z → (∀ t ∈ Icc s b, ∀ x, Q t x ≤ Z) →
        nativeLogGeometry S s b

/-- Retain the two endpoints for the pointwise estimate.
Only the integral hypotheses are restricted to the open interval. -/
theorem native_disc_log_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscLogGeometryContract S := by
  intro W L Q T V g μ hp hg hv hlog s b hs _ hb hact Z hz hq
  have hi : Icc s b ⊆ Ioo 0 T := fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt hb⟩
  have hm : volume.restrict (Ioo 0 (b - s)) ≤ timeMeasure (b - s) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  refine ⟨fun t ht => hg t (hi (Ioo_subset_Icc_self ht)), hact.2.mono_measure hm,
    W, L, 4 * Z, V, hp, by positivity, ?_, ?_⟩
  · intro t ht
    refine ⟨(hv t (hi ht)).1, (hv t (hi ht)).2, ?_⟩
    intro x hx
    rw [← ((hlog t (hi ht)).2 x hx).1]
    exact mul_le_mul_of_nonneg_left (hq t ht x) (by norm_num)
  filter_upwards [ae_mono hm hact.1, ae_restrict_mem measurableSet_Ioo] with r hi' hr
  have ht : s + r ∈ Icc s b :=
    ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  obtain ⟨hmem, he⟩ := hlog _ (hi ht)
  exact ⟨hi', fun x hx => (he x hx).2, hmem⟩

end DifferentialGeometry.PDE.RicciFlow
end
