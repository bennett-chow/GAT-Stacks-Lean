/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.InverseBounds
import RicciFlow.Geometry.Comparison.BallInclusions

/-! Actual Gram normalization and inverse bounds at buffered, possibly different centers. -/

noncomputable section
open Set Filter Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
/-- Actual averaged Gram congruence on a ball with an arbitrary compact
smoothness buffer. The buffer may be centered elsewhere. -/
theorem averagedGradientGram_transform_on_compact_buffer
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u : Fin k → M → ℝ}
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u a) U)
    {p : M} {R : ℝ} (hLK : riemannianBallOf g p R ⊆ K)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    averagedGradientGram g (transformCoordinates A u) p R =
      A * averagedGradientGram g u p R * Aᵀ := by
  let μ := riemannianVolumeMeasure I M g
  let L := riemannianBallOf g p R
  let ν := μ[|L]
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hLm : MeasurableSet L :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hdiff : ∀ᵐ x ∂ν, ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hLm fun x hx a =>
      ((hu a).contMDiffAt (hU.mem_nhds (hKU (hLK hx)))).mdifferentiableAt (by simp)
  have hint (a b : Fin k) : Integrable (fun x => F x a b) ν := by
    have hi := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hLK
      (hu a) (hu b) (μ := μ)
    change Integrable
      (fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) μ[|L]
    simpa only [Measure.restrict_apply_univ, ProbabilityTheory.cond] using hi.to_average
  have hm := Matrix.integral_congruence F hint A
  ext a b
  have hmab := congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T a b) hm
  change (∫ x, (A * F x * Aᵀ) a b ∂ν) =
    (A * averagedGradientGram g u p R * Aᵀ) a b at hmab
  rw [← hmab]
  apply integral_congr_ae
  filter_upwards [hdiff] with x hx
  exact (congrArg₂ (fun v w => g.inner x v w)
    (gradFun_matrix_rows g A u hx a) (gradFun_matrix_rows g A u hx b)).trans
      (congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T a b)
        (g.gramMatrix_matrix_rows x (fun j => gradFun g (u j) x) A))

/-- Recenter the exact Gram congruence inside a strict background buffer. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_transform_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R R₀ δ d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    averagedGradientGram g (transformCoordinates A u) x R =
      A * averagedGradientGram g u x R * Aᵀ := by
  have hU : IsOpen (riemannianBallOf g p R₀) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  exact averagedGradientGram_transform_on_compact_buffer g hU
    (hg.closedEBall_isCompact x R)
    (riemannianClosedBallOf_subset_of_edist_add_radius_lt g hd hR hxp hbuffer)
    (fun a => (h.smooth a).of_le (by simp))
    (fun z hz => (show riemannianEDistOf g x z < ENNReal.ofReal R from hz).le) A

/-- The original joint differential controls diagonal Gram averages on any
positive subball, including balls with a different center. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_diag_le_of_subset
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R R₀ δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hR : 0 < R)
    (hsub : riemannianBallOf g x R ⊆ riemannianBallOf g p R₀)
    (a : Fin k) : averagedGradientGram g u x R a a ≤ (1 + δ) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let L := riemannianBallOf g x R
  let ν := μ[|L]
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hR
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm0 hmfin
  have hLm : MeasurableSet L :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hle : ∀ᵐ x ∂ν, g.inner x (gradFun g (u a) x) (gradFun g (u a) x) ≤ (1 + δ) ^ 2 := by
    apply ProbabilityTheory.ae_cond_of_forall_mem hLm
    intro x hx
    have hh := h.gradient a x (hsub hx)
    have h0 := metric_inner_self_nonneg g x (gradFun g (u a) x)
    have hs := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)),
      h.tolerance_pos]
  have hi := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => metric_inner_self_nonneg g x (gradFun g (u a) x)))
    (integrable_const ((1 + δ) ^ 2) : Integrable (fun _ : M => (1 + δ) ^ 2) ν) hle
  change (∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u a) x) ∂ν) ≤ (1 + δ) ^ 2
  have hc : (∫ _x : M, (1 + δ) ^ 2 ∂ν) = (1 + δ) ^ 2 := by simp
  exact hi.trans_eq hc

/-- Entrywise inverse bounds at a family center inside the background smooth ball. -/
theorem PositiveNormalizedSplittingFamily.abs_inv_apply_le_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R₀ δ ρ ε R d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (a b : Fin k) : |(F.matrix R)⁻¹ a b| ≤ 1 + δ := by
  have hR0 := F.radius_pos.trans_le hρR
  have hn := F.normalized R hρR hR
  rw [h.averagedGradientGram_transform_of_center_buffer hg hR0.le hd hxp hbuffer] at hn
  have hsub := riemannianBallOf_subset_of_edist_add_radius_le g hd hR0.le hxp hbuffer.le
  exact Matrix.abs_inv_apply_le_of_normalization (by linarith [h.tolerance_pos])
    (F.det_pos hρR hR).ne' hn (h.averagedGradientGram_diag_le_of_subset hg hR0 hsub) a b

/-- The same original differential bound controls inverse operator norms at
all buffered family centers and all their valid scales. -/
theorem PositiveNormalizedSplittingFamily.norm_inv_le_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R₀ δ ρ ε R d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀) :
    ‖(F.matrix R)⁻¹‖ ≤ (k : ℝ) * (1 + δ) :=
  Matrix.linfty_opNorm_le_card_mul_of_apply_le _ (by linarith [h.tolerance_pos])
    (F.abs_inv_apply_le_of_center_buffer hg h hρR hR hd hxp hbuffer)

/-- A determinant lower bound at a buffered center, without a new splitting
hypothesis on the original map at that center. -/
theorem PositiveNormalizedSplittingFamily.det_lower_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R₀ δ ρ ε R d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀) :
    ((1 + δ) ^ k)⁻¹ ≤ (F.matrix R).det := by
  have hR0 := F.radius_pos.trans_le hρR
  have hn := F.normalized R hρR hR
  rw [h.averagedGradientGram_transform_of_center_buffer hg hR0.le hd hxp hbuffer] at hn
  have hsub := riemannianBallOf_subset_of_edist_add_radius_le g hd hR0.le hxp hbuffer.le
  exact Matrix.det_lower_of_positive_triangular_normalization
    (by linarith [h.tolerance_pos]) (F.lower R hρR hR) (F.det_pos hρR hR) hn
    (h.averagedGradientGram_diag_le_of_subset hg hR0 hsub)

end CheegerJiangNaber
