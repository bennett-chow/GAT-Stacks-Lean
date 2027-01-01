/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeDet
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Density comparison for a fixed background -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

/-- The conversion factor depends on the two fixed forms only. -/
def nativeFixedEllipticityContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : DifferentialForm II M 2) (y : M),
      IsReal11 Ω → PosAt Ω y → volumeRatio Ω θ y ≤ K * volumeRatio Ω h y

variable [T2Space M] [CompactSpace M]

/-- Compare the densities using continuity only for the two
fixed metrics. No regularity estimate on the variable form is used. -/
theorem native_fixed_density : nativeFixedEllipticityContract (E := E) (M := M) := by
  intro h θ hh hhp ht htp
  let q := metricOfPositiveReal11Form JJ θ canonicalRealTangentJ_sq ht htp
  let g := metricOfPositiveReal11Form JJ h canonicalRealTangentJ_sq hh hhp
  have ha : riemannianVolumeDensity q g = volumeRatio h θ := funext
    (MixedTrace.gram_compatibility E M h θ θ hh ht ht hhp htp).2.1
  have hc : Continuous (volumeRatio h θ) := ha ▸ (riemannianVolumeDensity_contMDiff q g).continuous
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro Ω y ho hop
  have ht0 := (twistedGram_posDef ht (htp y)).det_pos
  have hh0 := (twistedGram_posDef hh (hhp y)).det_pos
  have he : volumeRatio Ω θ y = volumeRatio h θ y * volumeRatio Ω h y := by
    unfold volumeRatio
    rw [← Real.sqrt_mul (div_nonneg hh0.le ht0.le)]
    congr 1
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK y (mem_univ y) :
      |volumeRatio h θ y| ≤ K).trans (le_max_right _ _)))
    (volumeRatio_pos ho hop hh (hhp y)).le

end DifferentialGeometry.PDE.RicciFlow
end
