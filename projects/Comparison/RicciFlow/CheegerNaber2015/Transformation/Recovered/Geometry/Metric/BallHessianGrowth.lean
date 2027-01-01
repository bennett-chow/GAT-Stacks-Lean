/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.NormalizedHessianEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Normed.Ring.ScaleGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Growth of normalized actual Hessian energy over all admissible radii.
Source: CN15 published Section 3.2, Claim 1, (3.54). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
open Integral.Measure Tensor0SBundle
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual splitting Hessian bounds transfer through the normalization family
with the invariant tensor norm and normalized Riemannian ball volume. -/
theorem integral_cond_hessian_energy_le_rpow_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hAt : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular)
    (hAp : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i, 0 < A r i i)
    (hA : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A r i b * u b y) x)
      (gradFun g (fun y => ∑ b, A r j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    (henergy : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ j, r ^ 2 *
      (∫ x, normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A r j b * u b y) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε ^ 2)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) (i : Fin k) :
    let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
    r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g (u i) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
      (k : ℝ) * ε ^ 2 * r ^ (2 * β) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hr0 : 0 < r := by linarith [hr.1]
  have hrρ : r < ρ := hr.2.trans_lt hRρ
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g p s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p) continuous_const
  have hKU : riemannianClosedBallOf g p r ⊆ riemannianBallOf g p ρ := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrρ)).mpr hrρ)
  have hSK : riemannianBallOf g p r ⊆ riemannianClosedBallOf g p r := by
    intro x hx
    change riemannianEDistOf g p x < ENNReal.ofReal r at hx
    exact hx.le
  have hunit : IsUnit (A r) := by
    apply (Matrix.isUnit_iff_isUnit_det (A r)).mpr
    apply isUnit_iff_ne_zero.mpr
    apply ne_of_gt
    rw [Matrix.det_of_isLowerTriangular (A r) (hAt r hr)]
    exact Finset.prod_pos fun j _ => hAp r hr j
  have hcomp := integral_cond_normSq_hessTensorAt_le_of_contMDiffOn g
    (hopen ρ) (hg.closedEBall_isCompact p r) hKU hSK (hopen r).measurableSet
    (A r) hunit u hu i (μ := μ)
  have hmat := (linfty_norm_gradient_normalizations_le_rpow_of_ricci_lower
    g hg p hn ha hRρ hRic u (fun j => (hu j).of_le (by simp))
    hε hsmall A hA₂ hAt hAp hA hr).2
  let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
    (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
  change ‖(A r)⁻¹‖ ≤ r ^ β at hmat
  change _ ≤ (k : ℝ) * ε ^ 2 * r ^ (2 * β)
  have hs : r ^ 2 * (∑ j, ∫ x,
      normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A r j b * u b y) x)
      ∂μ[|riemannianBallOf g p r]) ≤ (k : ℝ) * ε ^ 2 := by
    rw [mul_sum]
    simpa using sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => henergy r hr j)
  have hmatsq : ‖(A r)⁻¹‖ ^ 2 ≤ r ^ (2 * β) := by
    calc
      _ ≤ (r ^ β) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hr0.le _)).mpr hmat
      _ = r ^ (2 * β) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; ring
  calc
    _ ≤ r ^ 2 * (‖(A r)⁻¹‖ ^ 2 * ∑ j, ∫ x,
      normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A r j b * u b y) x)
      ∂μ[|riemannianBallOf g p r]) := mul_le_mul_of_nonneg_left hcomp (sq_nonneg _)
    _ = ‖(A r)⁻¹‖ ^ 2 * (r ^ 2 * ∑ j, ∫ x,
      normSq0S g x 2 (hessTensorAt g (fun y => ∑ b, A r j b * u b y) x)
      ∂μ[|riemannianBallOf g p r]) := by ring
    _ ≤ ‖(A r)⁻¹‖ ^ 2 * ((k : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ r ^ (2 * β) * ((k : ℝ) * ε ^ 2) :=
      mul_le_mul_of_nonneg_right hmatsq (by positivity)
    _ = _ := by ring
end DifferentialGeometry
