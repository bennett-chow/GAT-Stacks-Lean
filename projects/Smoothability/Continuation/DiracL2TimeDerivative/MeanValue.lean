import Continuation.DiracResidualContinuity.GeneralContinuity
import Mathlib.Analysis.Calculus.MeanValue

/-! Original L2 mean-value bounds from actual pointwise spinor derivatives. -/

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (s : TangentSpinLift I M)

local notation "S" => Fin 4 → ℂ

private local instance pointwiseSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance pointwiseSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance pointwiseSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance pointwiseSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance pointwiseSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance pointwiseSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance timeSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance timeSpinorReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

/-- A uniform bound on the original pointwise derivative energy controls variation in the
original integrated L2 norm, with the actual metric volume and no replacement section. -/
theorem norm_spinorL2Embedding_sub_le_of_pointwise_hasDerivAt
    (f f' : ℝ → s.SmoothSpinorL2) {U : Set ℝ} (hU : Convex ℝ U)
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun u => s.toSpinorSection (f u) x)
      (s.toSpinorSection (f' t) x) t)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ U, ∀ x, (s.spinorHermitianFiber x
      (s.toSpinorSection (f' t) x) (s.toSpinorSection (f' t) x)).re ≤ C ^ 2)
    {a b : ℝ} (ha : a ∈ U) (hbU : b ∈ U) :
    ‖s.spinorL2Embedding (f b) - s.spinorL2Embedding (f a)‖ ≤
      (2 * C * Real.sqrt (s.metricVolume univ).toReal) * ‖b - a‖ := by
  have hn (x : M) : ‖s.toSpinorSection (f b) x - s.toSpinorSection (f a) x‖ ≤ C * ‖b - a‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht x).hasDerivWithinAt) ?_ hU ha hbU
    intro t ht
    exact (sq_le_sq₀ (norm_nonneg _) hC).mp
      ((PositiveCliffordQuaternionic.norm_sq_le_spinorHermitian_self _).trans (hb t ht x))
  have he (x : M) : (s.spinorHermitianFiber x
      (s.toSpinorSection (f b - f a) x) (s.toSpinorSection (f b - f a) x)).re ≤
      (2 * C * ‖b - a‖) ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hn x)
    have hp := PositiveCliffordQuaternionic.spinorHermitian_self_le_four_norm_sq
      (s.toSpinorSection (f b) x - s.toSpinorSection (f a) x)
    change (s.spinorHermitianFiber x
      (s.toSpinorSection (f b) x - s.toSpinorSection (f a) x)
      (s.toSpinorSection (f b) x - s.toSpinorSection (f a) x)).re ≤ _
    calc
      _ ≤ 4 * ‖s.toSpinorSection (f b) x - s.toSpinorSection (f a) x‖ ^ 2 := hp
      _ ≤ 4 * (C * ‖b - a‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by ring
  rw [← map_sub]
  refine (s.norm_spinorL2Embedding_le_sqrt_of_pointwise (f b - f a)
    ((2 * C * ‖b - a‖) ^ 2) he).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * C * ‖b - a‖)]
  ring

end Smoothability.TangentSpinLift
