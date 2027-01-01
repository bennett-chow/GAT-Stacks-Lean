/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Local comparison of actual splitting transformations on Riemannian balls.
Source: CN15 published Section 3.2, Claim 1, (3.49)--(3.52). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local Ricci lower bound supplies both multiplicative comparisons of
positive triangular transformations on nearby balls. C¹ regularity on a slightly
larger open ball supplies every required integrability and volume-finiteness fact. -/
theorem linfty_norm_gradient_transitions_sub_one_le_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a r R ρ ε : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hrR : r ≤ R) (hRr : R ≤ 2 * r) (hRρ : R < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R) (-a / R ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A i b * u b y) x)
      (gradFun g (fun y => ∑ b, A j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    (hB : ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, B i b * u b y) x)
      (gradFun g (fun y => ∑ b, B j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p R]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (doublingConstant (Module.finrank ℝ E) a * ε) ∧
    ‖B * A⁻¹ - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
        (doublingConstant (Module.finrank ℝ E) a * ε) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g p s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p) continuous_const
  have hS0 : μ (riemannianBallOf g p r) ≠ 0 := by
    apply (hopen r).measure_ne_zero μ
    refine ⟨p, ?_⟩
    change riemannianEDistOf g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hKU : riemannianClosedBallOf g p R ⊆ riemannianBallOf g p ρ := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ((hr.trans_le hrR).trans hRρ)).mpr hRρ)
  have hLK : riemannianBallOf g p R ⊆ riemannianClosedBallOf g p R := by
    intro x hx
    change riemannianEDistOf g p x < ENNReal.ofReal R at hx
    exact hx.le
  exact linfty_norm_gradient_transitions_sub_one_le_of_contMDiffOn g u
    (hopen ρ) (hg.closedEBall_isCompact p R) hKU hLK (riemannianBallOf_mono g p hrR)
    (hopen R).measurableSet hu hS0 hε hsmall
    (riemannianBallOf_volume_doubling g hg p hn ha hr hrR hRr hRic)
    hAt hBt hAp hBp hA hB
end DifferentialGeometry
