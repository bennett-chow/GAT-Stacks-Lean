/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciRelativePowerMass
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute

/-! Actual small-ball averages controlled by the original L2 mass and relative geometry. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared absolute average on every small ball is controlled by the
original L2 mass, with explicit scale power and normalization by the reference
half-ball. Continuity supplies all integrability; no average bound is assumed. -/
theorem sq_ball_average_abs_le_local_L2
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o (1 / 2))
    {f : M → ℝ} (hf : ContinuousOn f (riemannianBallOf g o 2)) :
    (∫ y, |f y| ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ^ 2 ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r ^ Module.finrank ℝ E) *
        (∫ y in riemannianBallOf g o 1, f y ^ 2 ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let B := riemannianBallOf g x r
  let U := riemannianBallOf g o 1
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let W := μ.real B
  let D := Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r ^ Module.finrank ℝ E
  let F := ∫ y in U, f y ^ 2 ∂μ
  let ν := μ[|B]
  have hW := riemannianBall_volume_ne_zero_ne_top g hg x hr
  have hV := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
  have hWpos : 0 < W := ENNReal.toReal_pos hW.1 hW.2
  have hVpos : 0 < V := ENNReal.toReal_pos hV.1 hV.2
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hW.1 hW.2
  have hx' : dist o x ≤ 1 / 2 := by
    change edist o x ≤ ENNReal.ofReal (1 / (2 : ℝ)) at hx
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  have hBU : B ⊆ U := by
    intro y hy
    change edist o y < ENNReal.ofReal 1
    rw [edist_lt_ofReal]
    change edist x y < ENNReal.ofReal r at hy
    rw [edist_lt_ofReal] at hy
    have hh := dist_triangle o x y
    linarith
  have hKU : riemannianClosedBallOf g o 1 ⊆ riemannianBallOf g o 2 := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  have hUK : U ⊆ riemannianClosedBallOf g o 1 :=
    fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal 1 from hy).le
  have hfi : IntegrableOn f U μ :=
    ((hf.mono hKU).integrableOn_compact (hg.closedEBall_isCompact o 1)).mono_set hUK
  have hf2i : IntegrableOn (fun y => f y ^ 2) U μ :=
    (((hf.mono hKU).pow 2).integrableOn_compact (hg.closedEBall_isCompact o 1)).mono_set hUK
  have hfν : Integrable f ν := (hfi.mono_set hBU).smul_measure (ENNReal.inv_ne_top.mpr hW.1)
  have hf2ν : Integrable (fun y => f y ^ 2) ν :=
    (hf2i.mono_set hBU).smul_measure (ENNReal.inv_ne_top.mpr hW.1)
  have hF : 0 ≤ F := integral_nonneg (fun y => sq_nonneg (f y))
  have hD : 0 ≤ D := by positivity
  have hmass : V ≤ D * W :=
    riemannianBall_relative_power_mass g hg hn o hr (by linarith) hRic hx
  have hsmall : (∫ y in B, f y ^ 2 ∂μ) ≤ F :=
    setIntegral_mono_set hf2i (Eventually.of_forall (fun y => sq_nonneg (f y)))
      (Eventually.of_forall hBU)
  have hs : (∫ y, f y ^ 2 ∂ν) ≤ D * F / V := by
    have he : (∫ y, f y ^ 2 ∂ν) = (∫ y in B, f y ^ 2 ∂μ) / W := by
      simp only [ν, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      change W⁻¹ * (∫ y in B, f y ^ 2 ∂μ) = _
      ring
    rw [he]
    apply (div_le_div_of_nonneg_right hsmall hWpos.le).trans
    apply (div_le_div_iff₀ hWpos hVpos).mpr
    have hh := mul_le_mul_of_nonneg_left hmass hF
    nlinarith only [hh]
  have hbound0 : 0 ≤ D * F / V := by positivity
  have ha := integral_abs_le_mul_measureReal_of_integral_sq_le ν f hfν hf2ν
    (by simp [Measure.real]) (Real.sqrt_nonneg (D * F / V)) (by
      simpa [Measure.real, Real.sq_sqrt hbound0] using hs)
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at ha
  have hh := pow_le_pow_left₀ (integral_nonneg (fun y => abs_nonneg (f y))) ha 2
  rw [Real.sq_sqrt hbound0] at hh
  exact hh
end DifferentialGeometry
