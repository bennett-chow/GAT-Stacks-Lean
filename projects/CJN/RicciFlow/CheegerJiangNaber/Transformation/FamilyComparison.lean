/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.PreliminaryContract
import RicciFlow.CheegerJiangNaber.Transformation.AdjacentTransitions

/-! Canonical overlap and adjacent comparisons for normalized splitting families. -/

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

/-- Congruence on a smaller ball follows from the original map's smoothness
on a strictly larger ball. No splitting estimate on the smaller ball is assumed. -/
theorem IsHarmonicSplittingOnBall.averagedGradientGram_transform_of_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R R₀ δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hRR₀ : R < R₀)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    averagedGradientGram g (transformCoordinates A u) p R =
      A * averagedGradientGram g u p R * Aᵀ := by
  let μ := riemannianVolumeMeasure I M g
  let L := riemannianBallOf g p R
  let ν := μ[|L]
  let K := riemannianClosedBallOf g p R
  let U := riemannianBallOf g p R₀
  let F : M → Matrix (Fin k) (Fin k) ℝ :=
    fun x a b => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hLm : MeasurableSet L :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hK : IsCompact K := hg.closedEBall_isCompact p R
  have hKU : K ⊆ U := fun x hx =>
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff h.radius_pos).mpr hRR₀)
  have hLK : L ⊆ K := fun x hx =>
    (show riemannianEDistOf g p x < ENNReal.ofReal R from hx).le
  have hdiff : ∀ᵐ x ∂ν, ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hLm fun x hx a =>
      ((h.smooth a).contMDiffAt (hU.mem_nhds (hKU (hLK hx)))).mdifferentiableAt (by simp)
  have hint (a b : Fin k) : Integrable (fun x => F x a b) ν := by
    have hi := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hLK
      ((h.smooth a).of_le (by simp)) ((h.smooth b).of_le (by simp)) (μ := μ)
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

/-- Positive exactly normalized families for the same original map agree on
the overlap of their valid scale intervals, even with different tolerances. -/
theorem PositiveNormalizedSplittingFamily.matrix_eq_on_overlap
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r₁ r₂ ε₁ ε₂ s : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r₁ ε₁)
    (G : PositiveNormalizedSplittingFamily g u p r₂ ε₂)
    (hr₁ : r₁ ≤ s) (hr₂ : r₂ ≤ s) (hs : s ≤ 1) : F.matrix s = G.matrix s := by
  have hF := F.normalized s hr₁ hs
  have hG := G.normalized s hr₂ hs
  rw [h.averagedGradientGram_transform_of_buffer hg (by linarith : s < 2)] at hF hG
  exact Matrix.eq_of_lower_triangular_positive_normalizations
    (F.lower s hr₁ hs) (G.lower s hr₂ hs)
    (F.positive_diagonal s hr₁ hs) (G.positive_diagonal s hr₂ hs) hF hG

/-- One normalized family has both adjacent transition bounds wherever both
scales are valid. The volume loss is derived from the Ricci hypothesis. -/
theorem PositiveNormalizedSplittingFamily.norm_adjacent_transitions [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε s : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hkn : k ≤ Module.finrank ℝ E) (hrs : r ≤ s) (hs : 2 * s ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖F.matrix s * (F.matrix (2 * s))⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖F.matrix (2 * s) * (F.matrix s)⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
  have hs0 : 0 < s := F.radius_pos.trans_le hrs
  have hs1 : s ≤ 1 := by linarith
  have hr2s : r ≤ 2 * s := by linarith
  exact h.norm_adjacent_transitions hg hκ hκ1 hRic hkn hs
    (F.lower s hrs hs1) (F.lower (2 * s) hr2s hs)
    (F.positive_diagonal s hrs hs1) (F.positive_diagonal (2 * s) hr2s hs)
    (F.splitting s hrs hs1) (F.splitting (2 * s) hr2s hs) hsmall

end CheegerJiangNaber
