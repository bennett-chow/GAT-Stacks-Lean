/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals

/-!
# The differential Perelman bracket and its expectation

The bracket `tau * (2 Δf - |∇f|² + R) + f - n` is the scalar quantity
in Bamler III `eq_almost_self_similar_2`. Its expectation under a positive
smooth density is the canonical W entropy by weighted integration by parts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The differential Perelman bracket, using the actual metric Laplacian,
gradient norm, scalar curvature and dimension. -/
def perelmanDifferentialBracket (g : SmoothRiemannianMetric I M) (tau : ℝ)
    (f : M → ℝ) (x : M) : ℝ :=
  tau * (2 * laplacian (LeviCivita g) g f x - normGradSqFun g f x + metricScalarAt g x) +
    f x - (Module.finrank ℝ E : ℝ)

variable [I.Boundaryless]

/-- A smooth potential gives a smooth differential bracket. -/
theorem perelmanDifferentialBracket_contMDiff (g : SmoothRiemannianMetric I M)
    (tau : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (perelmanDifferentialBracket g tau f) := by
  exact ((contMDiff_const.mul (((contMDiff_const.mul
    (contMDiff_laplacian_leviCivita g hf)).sub (normGradSqFun_contMDiff g hf)).add
      (metricScalar_smooth g))).add hf).sub contMDiff_const

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted integration by parts identifies the differential bracket's
expectation with W. No probability normalization is needed for this identity. -/
theorem integral_density_perelmanDifferentialBracket
    (g : SmoothRiemannianMetric I M) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    (∫ x, u x * perelmanDifferentialBracket g tau
      (perelmanPotential (Module.finrank ℝ E) tau u) x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) = densityWEntropy g tau u := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) tau u
  let L := laplacian (LeviCivita g) g f
  let q := normGradSqFun g f
  let R := metricScalarAt g
  let n : ℝ := Module.finrank ℝ E
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos
  have hL := contMDiff_laplacian_leviCivita g hf
  have hq := normGradSqFun_contMDiff g hf
  have hR := metricScalar_smooth g
  have hiL : Integrable (fun x ↦ u x * L x) μ :=
    (hu.mul hL).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiq : Integrable (fun x ↦ u x * q x) μ :=
    (hu.mul hq).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ tau * (q x + R x) + f x - n) :=
    ((contMDiff_const.mul (hq.add hR)).add hf).sub contMDiff_const
  have hiW : Integrable (fun x ↦ u x * (tau * (q x + R x) + f x - n)) μ :=
    (hu.mul hW).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIBP : (∫ x, u x * L x ∂μ) = ∫ x, u x * q x ∂μ :=
    integral_density_laplacian_potential g (Module.finrank ℝ E) htau hu hpos hf
  change (∫ x, u x * (tau * (2 * L x - q x + R x) + f x - n) ∂μ) = _
  calc
    _ = ∫ x, u x * (tau * (q x + R x) + f x - n) +
        (2 * tau) * (u x * L x - u x * q x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = densityWEntropy g tau u +
        (2 * tau) * ((∫ x, u x * L x ∂μ) - ∫ x, u x * q x ∂μ) := by
      rw [integral_add (f := fun x ↦ u x * (tau * (q x + R x) + f x - n))
        (g := fun x ↦ (2 * tau) * (u x * L x - u x * q x)) hiW
        ((hiL.sub hiq).const_mul (2 * tau)), integral_const_mul,
        integral_sub hiL hiq]
      rfl
    _ = _ := by rw [hIBP, sub_self, mul_zero, add_zero]

end DifferentialGeometry.PDE.RicciFlow.Entropy
