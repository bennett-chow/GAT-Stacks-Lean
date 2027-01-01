/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.CutoffEvolution
import RicciFlow.CheegerJiangNaber.Heat.CompactKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The global entropy derivative and monotonicity on compact manifolds.
The compact connected spectral construction discharges kernel existence here.
This proves the compact case of Lemma 4.19, not its complete noncompact case. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- The global pointed entropy is a genuine integrable quantity on compact
manifolds at every positive time. -/
theorem PositiveHeatKernel.integrable_entropyDensity_of_compact (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (pointedEntropyDensity g n K.density t x) (kernelMeasure g K.density t x) := by
  let : IsProbabilityMeasure (kernelMeasure g K.density t x) := K.isProbabilityMeasure ht x
  exact (K.entropyDensity_smooth n ht x).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Compactness justifies the global formula without a boundary-at-infinity
term. No Ricci sign is needed for this equality. -/
theorem PositiveHeatKernel.pointedEntropy_hasDerivAt_of_compact (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) :
    HasDerivAt (fun s => pointedEntropy g (Module.finrank ℝ E) K.density s x)
      (-2 * t * ∫ y, entropyDissipation g (Module.finrank ℝ E) K.density t x y
        ∂kernelMeasure g K.density t x) t := by
  simpa only [mul_one, laplacian_const, mul_zero, integral_zero, zero_sub, neg_mul,
    pointedEntropy] using K.cutoffEntropy_hasDerivAt
      (φ := fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _) ht x

/-- Nonnegative Ricci curvature gives the global monotonicity in Lemma 4.19
on compact manifolds, with the actual dimension and the actual heat density. -/
theorem PositiveHeatKernel.pointedEntropy_antitoneOn_of_compact (K : PositiveHeatKernel g)
    (hRic : RicciBoundedBelow g 0) (x : M) :
    AntitoneOn (fun s => pointedEntropy g (Module.finrank ℝ E) K.density s x) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) := K.pointedEntropy_hasDerivAt_of_compact ht x
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(hd t ht').deriv]
  apply mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [ht'])
  apply integral_nonneg
  intro y
  apply entropyDissipation_nonneg
  intro v
  simpa only [zero_mul] using hRic y v

end CheegerJiangNaber
