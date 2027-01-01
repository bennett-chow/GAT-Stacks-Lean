/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.GradientEndpoint
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryIntegrand

/-! The pointwise heat bounds discharge the singular-endpoint integrability
obligation for the exact local entropy correction. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The lower Gaussian logarithm estimate already implies polynomial upper
growth for the density. The coefficient is independent of both spatial points. -/
theorem PositiveHeatKernel.density_le_polynomial_of_gaussian
    (K : PositiveHeatKernel g) (n : ℕ) {C t : ℝ} (ht : 0 < t) {x y : M}
    (hb : GaussianLogBoundsAt g n K.density C t x y) :
    K.density t x y ≤ ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp C) *
      t ^ (-((n : ℝ) / 2)) := by
  have h0 : 0 ≤ (riemannianEDistOf g x y).toReal ^ 2 / (6 * t) := by positivity
  have he := K.density_le_of_log_lower n ht x y
    (A := 0) (C := C) (by have hh := hb.lower; linarith)
  simpa only [neg_zero, Real.exp_zero, mul_one, one_mul, neg_div,
    mul_assoc, mul_left_comm, mul_comm] using he

variable [I.Boundaryless]

/-- No endpoint integrability oracle is needed: Theorem 4.14's pointwise bounds
on the triple cutoff ball imply integrability of Definition 4.20's correction. -/
theorem EntropyCutoff.gradientCorrection_intervalIntegrable_of_gaussian
    {p : M} {δ Ccut C T : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (n : ℕ) (hδ : 0 < δ) (hT : 0 < T) (x : M)
    (hlog : ∀ t ∈ Ioc 0 T, ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
      GaussianLogBoundsAt g n K.density C t x y) :
    IntervalIntegrable (fun t => 4 * t * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n K.density A.value t x) volume 0 T := by
  apply K.gradientCorrection_intervalIntegrable n A.smooth A.compact_support A.nonneg
    (A := (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp C) (p := (n : ℝ) / 2)
    (by positivity) (by positivity) hT δ x
  intro t ht y hy
  have hys : y ∈ riemannianBallOf g p (3 * δ⁻¹) := by
    rcases hy with hy | hy
    · exact (A.support_subset hy).trans_le (ENNReal.ofReal_le_ofReal (by
        have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
        linarith : 2 * δ⁻¹ ≤ 3 * δ⁻¹))
    · exact A.laplacian_support_subset_triple hδ hy
  exact K.density_le_polynomial_of_gaussian n ht.1 (hlog t ht y hys)

end CheegerJiangNaber
