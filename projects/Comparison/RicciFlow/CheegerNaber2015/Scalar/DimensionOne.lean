/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.LowDimension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import RicciFlow.CheegerNaber2015.Splitting.Nonconstant
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-!
# Scalar transformation in dimension one

On a connected one-dimensional ball a harmonic function has constant gradient
length and zero Hessian. One positive scalar therefore works simultaneously on
every subball to every positive tolerance.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A nondegenerate harmonic function on a one-dimensional ball admits a
single normalization which splits every positive-radius subball. -/
theorem exists_scalar_normalization_of_harmonic_dim_one (hn : Module.finrank ℝ E = 1)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g p R))
    (hh : ∀ y ∈ riemannianBallOf g p R, laplacian (LeviCivita g) g u y = 0)
    (hne : ∃ y ∈ riemannianBallOf g p R, gradFun g u y ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ (x : M) (r ε : ℝ), 0 < r → 0 < ε →
      riemannianBallOf g x r ⊆ riemannianBallOf g p R →
      IsComponentSplittingOnBall g (fun (_ : Fin 1) y => a * u y) x r ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g p R,
    isOpen_lt (continuous_riemannianEDist g p) continuous_const⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (isPathConnected_riemannianBallOf g p hR).isConnected.isPreconnected
  obtain ⟨c, hc⟩ := exists_gradient_length_eq_const_of_harmonic_dim_one hn g U hu hh
  obtain ⟨z, hz, hnz⟩ := hne
  have hcp : 0 < c := by
    rw [← hc ⟨z, hz⟩]
    exact Real.sqrt_pos.mpr (g.pos z _ hnz)
  let f : M → ℝ := fun y => c⁻¹ * u y
  have hf := contMDiffOn_harmonic_combination g (fun _ : Fin 1 => u) U.isOpen
    (fun _ => hu) (fun _ => hh) (fun _ => c⁻¹)
  simp only [Fin.sum_univ_one] at hf
  have hunit (y : M) (hy : y ∈ U) : Real.sqrt (normGradSqFun g f y) = 1 := by
    have hd := ((hu y hy).contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    have hs := Geometry.Connection.gradFun_const_smul g c⁻¹ hd
    change gradFun g f y = c⁻¹ • gradFun g u y at hs
    rw [normGradSqFun_def, hs, sqrt_inner_smul, abs_of_pos (inv_pos.mpr hcp)]
    exact (congrArg (c⁻¹ * ·) (hc ⟨y, hy⟩)).trans (inv_mul_cancel₀ hcp.ne')
  refine ⟨c⁻¹, inv_pos.mpr hcp, ?_⟩
  intro x r ε hr hε hsub
  let B := riemannianBallOf g x r
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hr
  refine ⟨hr, hε, hm0, hmfin, fun _ => hf.1.mono hsub, fun _ y hy => hf.2 y (hsub hy),
    fun _ y hy => (hunit y (hsub hy)).le.trans (by linarith), ?_, ?_⟩
  · intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    have hg0 : ∀ y ∈ B, g.inner y (gradFun g f y) (gradFun g f y) = 1 := by
      intro y hy
      have hs := Real.sq_sqrt (metric_inner_self_nonneg g y (gradFun g f y))
      change Real.sqrt (normGradSqFun g f y) ^ 2 = _ at hs
      simpa only [hunit y (hsub hy), one_pow] using hs.symm
    calc
      _ = ∫⁻ _ : M, (0 : ℝ≥0∞) ∂(riemannianVolumeMeasure I M g)[|B] := by
        apply lintegral_congr_ae
        filter_upwards [ProbabilityTheory.ae_cond_mem hB.measurableSet] with y hy
        change ENNReal.ofReal ((g.inner y (gradFun g f y) (gradFun g f y) -
          if i = i then 1 else 0) ^ 2) = 0
        rw [hg0 y hy]
        norm_num
      _ < _ := by simp [ENNReal.ofReal_pos, sq_pos_of_pos hε]
  · intro i
    have he : (∫⁻ y, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g f y))
        ∂(riemannianVolumeMeasure I M g)[|B]) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ProbabilityTheory.ae_cond_mem hB.measurableSet] with y hy
      change ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g f y)) = 0
      rw [normSq_hessTensorAt_eq_zero_of_harmonic_dim_one hn g U.isOpen hf.1
        (hsub hy) (hf.2 y (hsub hy)), ENNReal.ofReal_zero]
    change ENNReal.ofReal (r ^ 2) * _ < ENNReal.ofReal (ε ^ 2)
    rw [he, mul_zero]
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)

end DifferentialGeometry
