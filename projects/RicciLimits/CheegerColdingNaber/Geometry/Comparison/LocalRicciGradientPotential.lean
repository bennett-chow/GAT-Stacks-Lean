/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalRicciNestedMean
import CheegerColdingNaber.Geometry.Measure.RiemannianBallMeanLimit
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A pointwise dyadic gradient potential obtained from actual local Ricci geometry. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
  Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar value minus its actual ball mean is bounded by a summable
dyadic potential of the actual gradient. Both the summability and the estimate
follow from local smoothness and Ricci geometry; neither is an input. -/
theorem abs_sub_ball_average_le_dyadic_gradient_potential
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 6)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 1)) :
    let R := fun j : ℕ => r * (1 / (2 : ℝ)) ^ j
    let P := fun j => R j * ∫ y, Real.sqrt (normGradSqFun g f y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * R j)]
    Summable P ∧
    |f o - ∫ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]| ≤
      localRicciNestedMeanBound (Module.finrank ℝ E) * ∑' j, P j := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let R := fun j : ℕ => r * (1 / (2 : ℝ)) ^ j
  let e := fun x => Real.sqrt (normGradSqFun g f x)
  let G := fun j => ∫ y, e y ∂μ[|riemannianBallOf g o (3 * R j)]
  let P := fun j => R j * G j
  let A := fun j => ∫ y, f y ∂μ[|riemannianBallOf g o (R j)]
  let C := localRicciNestedMeanBound (Module.finrank ℝ E)
  have hR (j : ℕ) : 0 < R j := mul_pos hr (pow_pos (by norm_num) j)
  have hRr (j : ℕ) : R j ≤ r :=
    mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hR2 (j : ℕ) : R j < 1 := (hRr j).trans_lt (by linarith)
  have hRs (j : ℕ) : R (j + 1) = R j / 2 := by dsimp only [R]; rw [pow_succ]; ring
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 1))
  let K := riemannianClosedBallOf g o (3 / 4)
  have hK : IsCompact K := hg.closedEBall_isCompact o (3 / 4)
  have hKU : K ⊆ riemannianBallOf g o 1 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num))
  have hec : ContinuousOn e K :=
    ((contMDiffOn_inner_gradFun g hU hf hf).continuousOn.mono hKU).sqrt
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hec).bddAbove
  have heB (x : M) (hx : x ∈ K) : e x ≤ B := hB ⟨x, hx, rfl⟩
  have hBK (j : ℕ) : riemannianBallOf g o (3 * R j) ⊆ K := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal (3 * R j) from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [hRr j]))
  have hG0 (j : ℕ) : 0 ≤ G j := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have hGB (j : ℕ) : G j ≤ B := by
    have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 3 * R j)
    let ν := μ[|riemannianBallOf g o (3 * R j)]
    let : IsProbabilityMeasure ν :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hmass.1 hmass.2
    have hei : Integrable e ν := ((hec.integrableOn_compact hK).mono_set (hBK j)).smul_measure
      (ENNReal.inv_ne_top.mpr hmass.1)
    have hh := integral_mono_ae hei (integrable_const B)
      (ProbabilityTheory.ae_cond_of_forall_mem
        (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
        (fun x hx => heB x (hBK j hx)))
    simpa [Measure.real] using hh
  have hP0 (j : ℕ) : 0 ≤ P j := mul_nonneg (hR j).le (hG0 j)
  have hsum : Summable P := by
    apply Summable.of_nonneg_of_le hP0
      (fun j => (mul_le_mul_of_nonneg_left (hGB j) (hR j).le).trans_eq ?_)
      (summable_geometric_two.mul_left (r * B))
    dsimp only [R]
    ring
  have hlim : Tendsto A atTop (𝓝 (f o)) :=
    tendsto_riemannian_ball_average g hg o (by norm_num : (0 : ℝ) < 1)
      hf.continuousOn hR hR2 (by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul r)
  have hstep (j : ℕ) : dist (A j) (A (j + 1)) ≤ C * P j := by
    have hh := abs_sub_dyadic_ball_average_le_uniform_gradient g hg hn o
      (hR j) ((hRr j).trans hr1) hRic (hf.of_le (by simp))
    rw [← hRs] at hh
    change |A (j + 1) - A j| ≤ C * R j * G j at hh
    simpa only [Real.dist_eq, abs_sub_comm, mul_assoc] using hh
  have hb := dist_le_tsum_of_dist_le_of_tendsto₀ _ hstep (hsum.mul_left C) hlim
  refine ⟨hsum, ?_⟩
  rw [tsum_mul_left] at hb
  simpa only [A, R, pow_zero, mul_one, Real.dist_eq, abs_sub_comm] using hb
/-- On every center in B1 of the original domain, local Ricci control on B2
supplies the same dyadic-potential constant. The test function is the actual
locally smooth function on that original domain. -/
theorem forall_inner_ball_gradient_potential
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 6)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2)) :
    ∀ x ∈ riemannianBallOf g o 1,
    let R := fun j : ℕ => r * (1 / (2 : ℝ)) ^ j
    let P := fun j => R j * ∫ y, Real.sqrt (normGradSqFun g f y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (3 * R j)]
    Summable P ∧
    |f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]| ≤
      localRicciNestedMeanBound (Module.finrank ℝ E) * ∑' j, P j := by
  intro x hx
  have hsub : riemannianBallOf g x 1 ⊆ riemannianBallOf g o 2 := by
    intro y hy
    have hh := (riemannianEDistOf_triangle g o x y).trans_lt (ENNReal.add_lt_add hx hy)
    change riemannianEDistOf g o y < ENNReal.ofReal 2
    norm_num at hh ⊢
    exact hh
  exact abs_sub_ball_average_le_dyadic_gradient_potential g hg hn x hr hr1
    (fun y hy => hRic y (hsub hy)) (hf.mono hsub)
end DifferentialGeometry
