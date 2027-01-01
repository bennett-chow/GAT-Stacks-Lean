/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.LocalEvolution
import RicciFlow.CheegerJiangNaber.Entropy.CorrectedDissipation

/-! The full differential inequality and its positive-time integrated form.
The geometric boundary estimate and integrability from zero remain explicit
premises; no heat-kernel estimate is silently supplied by these reductions. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full first inequality in Theorem 4.22(1), conditional on its actual
cutoff-boundary estimate and the time-integrability needed by the definition.
The Ricci lower bound is needed separately for the sign of the right side. -/
theorem PositiveHeatKernel.localEntropy_deriv_le_correctedDissipation_of_boundary_bound
    (K : PositiveHeatKernel g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (C : ℝ) (x : M)
    (hInt : IntervalIntegrable (fun s => 4 * s * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) volume 0 t)
    (hboundary : (∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
        laplacian (LeviCivita g) g φ y ∂kernelMeasure g K.density t x) ≤
      C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) :
    deriv (fun s => localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C s x) t ≤
      -2 * t * localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ t x := by
  rw [(K.localPointedEntropy_hasDerivAt hφ hc hδ ht C x hInt).deriv,
    K.localizedCorrectedDissipation_eq hφ hc δ ht x]
  nlinarith only [hboundary]

/-- The entropy drop controls the full time-weighted corrected energy on any
closed positive time interval. Its time integrability is proved from the
joint smoothness and compact support, rather than postulated. -/
theorem PositiveHeatKernel.integral_correctedDissipation_le_localEntropy_drop
    (K : PositiveHeatKernel g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) (C : ℝ) (x : M)
    (hInt : ∀ t ∈ Icc a b, IntervalIntegrable
      (fun s => 4 * s * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
        localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) volume 0 t)
    (hboundary : ∀ t ∈ Icc a b,
      (∫ y, pointedEntropyDensity g (Module.finrank ℝ E) K.density t x y *
        laplacian (LeviCivita g) g φ y ∂kernelMeasure g K.density t x) ≤
          C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) :
    (∫ t in a..b, 2 * t *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ t x) ≤
      localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C a x -
        localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C b x := by
  let F := fun t => localPointedEntropy g (Module.finrank ℝ E) K.density φ δ C t x
  have hd (t : ℝ) (ht : t ∈ Icc a b) :=
    K.localPointedEntropy_hasDerivAt hφ hc hδ (ha.trans_le ht.1) C x (hInt t ht)
  have hF : ContinuousOn (fun t => -F t) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.neg.continuousWithinAt
  have hE : IntegrableOn (fun t => 2 * t *
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ t x) (Icc a b) :=
    ((continuousOn_const.mul continuousOn_id).mul
      ((K.correctedDissipation_continuousOn hφ hc δ x).mono
        (fun t ht => ha.trans_le ht.1))).integrableOn_Icc
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hF
    (g' := fun t => -deriv F t)
    (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.hasDerivAt.neg.hasDerivWithinAt)
    hE (fun t ht => by
      have hmem : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      have hineq := K.localEntropy_deriv_le_correctedDissipation_of_boundary_bound
        hφ hc hδ (ha.trans_le hmem.1) C x (hInt t hmem) (hboundary t hmem)
      change _ ≤ -deriv F t
      dsimp only [F]
      nlinarith only [hineq])
  simpa only [neg_sub_neg] using hi

end CheegerJiangNaber
