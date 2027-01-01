import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCompactness

/-! Pointwise frame selection for actual smooth Riemannian metrics. Only metric
coefficients and the prescribed unit normal converge; the horizontal frames are
constructed and their subsequential convergence is proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual positive scalar product at a point, packaged independently of
the auxiliary norm used on the tangent-space model. -/
def sectionalPointMetricData (g : SmoothRiemannianMetric I M) (x : M) :
    MetricFiberData (TangentSpace I x) :=
  MetricFiberData.ofBilinForm (g.inner x).toBilinForm
    ⟨fun v w => g.symm x v w⟩ (fun v hv => g.pos x v hv)

@[simp] theorem sectionalPointMetricData_inner (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    (sectionalPointMetricData g x).inner v w = g.inner x v w := rfl

@[simp] theorem sectionalPointMetricData_innerCLM (g : SmoothRiemannianMetric I M) (x : M) :
    (sectionalPointMetricData g x).innerCLM = g.inner x := by
  ext v w
  rfl

/-- Actual orthonormal frames at one chart point can be selected and extracted
from converging metric coefficients and a converging prescribed unit normal.
This applies at the centered point and at each fixed earlier spacetime point. -/
theorem exists_actual_metric_frame_subsequence
    {ι : Type*} [Finite ι]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 4) (B : Module.Basis ι ℝ (TangentSpace I x))
    (hmetric : ∀ i j, Tendsto (fun n => (g n).inner x (B i) (B j)) atTop
      (𝓝 (g₀.inner x (B i) (B j))))
    (v : ℕ → TangentSpace I x) (v₀ : TangentSpace I x)
    (hvunit : ∀ n, (g n).inner x (v n) (v n) = 1)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ b : ℕ → Module.Basis (Fin 4) ℝ (TangentSpace I x),
      ∃ b₀ : Fin 4 → TangentSpace I x, ∃ k : ℕ → ℕ,
      (∀ n, b n 0 = v n) ∧
      (∀ n i j, (g n).inner x (b n i) (b n j) = if i = j then 1 else 0) ∧
      StrictMono k ∧ Tendsto (fun n i => b (k n) i) atTop (𝓝 b₀) ∧
      b₀ 0 = v₀ ∧ ∀ i j, g₀.inner x (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
  have hq := bilinear_tendsto_of_basis_coefficients B
    (fun n => (g n).inner x) (g₀.inner x) hmetric
  have hq' : Tendsto (fun n => (sectionalPointMetricData (g n) x).innerCLM) atTop
      (𝓝 (sectionalPointMetricData g₀ x).innerCLM) := by
    simpa only [sectionalPointMetricData_innerCLM] using hq
  exact exists_metric_frame_sequence_with_normal (fun n => sectionalPointMetricData (g n) x)
    (sectionalPointMetricData g₀ x) hq' hdim v v₀ hvunit hv

end Pointwise

section ChartConvergence
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth metric convergence and convergence of the actual unit normal produce
actual adapted frames and convergence of their genuine horizontal Hodge matrices.
No horizontal frame or curvature coefficient convergence is supplied. -/
theorem exists_adapted_frame_hodge_subsequence_of_chart_convergence
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    (hdim : Module.finrank ℝ E = 4)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (g n) p i j) (chartGramOnE g₀ p i j))
    {z : E} (hz : z ∈ W)
    (v : ℕ → TangentSpace I ((extChartAt I p).symm z))
    (v₀ : TangentSpace I ((extChartAt I p).symm z))
    (hvunit : ∀ n, (g n).inner ((extChartAt I p).symm z) (v n) (v n) = 1)
    (hv : Tendsto v atTop (𝓝 v₀)) :
    ∃ b : ℕ → Module.Basis (Fin 4) ℝ (TangentSpace I ((extChartAt I p).symm z)),
      ∃ b₀ : Fin 4 → TangentSpace I ((extChartAt I p).symm z), ∃ k : ℕ → ℕ,
      (∀ n, b n 0 = v n) ∧
      (∀ n i j, (g n).inner ((extChartAt I p).symm z) (b n i) (b n j) =
        if i = j then 1 else 0) ∧
      StrictMono k ∧ Tendsto (fun n i => b (k n) i) atTop (𝓝 b₀) ∧
      b₀ 0 = v₀ ∧
      (∀ i j, g₀.inner ((extChartAt I p).symm z) (b₀ i) (b₀ j) =
        if i = j then 1 else 0) ∧
      Tendsto (fun n => pointwiseHorizontalHodgeMatrix (g (k n))
        ((extChartAt I p).symm z) (fun i => b (k n) i.succ)) atTop
        (𝓝 (pointwiseHorizontalHodgeMatrix g₀ ((extChartAt I p).symm z)
          (fun i => b₀ i.succ))) := by
  have hx := extChartAt_symm_mem_trivializationAt_baseSet p (hWt hz)
  have hmetric : ∀ i j : CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun n => (g n).inner ((extChartAt I p).symm z)
        (chartBasisFamily p hx i) (chartBasisFamily p hx j)) atTop
      (𝓝 (g₀.inner ((extChartAt I p).symm z)
        (chartBasisFamily p hx i) (chartBasisFamily p hx j))) := by
    intro i j
    simpa only [chartBasisFamily_apply, chartGramOnE, chartGramMatrix_apply] using
      tendsto_of_cInf (hgram i j) hz
  obtain ⟨b, b₀, k, hfirst, hON, hk, hb, hbfirst, hbON⟩ :=
    exists_actual_metric_frame_subsequence g g₀ _ hdim (chartBasisFamily p hx)
      hmetric v v₀ hvunit hv
  refine ⟨b, b₀, k, hfirst, hON, hk, hb, hbfirst, hbON, ?_⟩
  apply pointwiseHorizontalHodgeMatrix_tendsto_of_smooth_metric_charts
    (fun n => g (k n)) g₀ p hW hWt (fun i j => (hgram i j).comp_subseq hk)
    isCompact_singleton (singleton_subset_iff.mpr hz) (fun _ => z)
    (fun _ => mem_singleton z) (mem_singleton z) tendsto_const_nhds
  intro i j
  have hbi := (tendsto_pi_nhds.mp hb) i.succ
  exact (((chartModelBasis E).coord j).toContinuousLinearMap.continuous.comp
    ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
      ((extChartAt I p).symm z)).continuous).continuousAt.tendsto.comp hbi

/-- Extract the given adapted frames themselves. This preserves a minimizing
sequence and supplies the actual Hodge limit, rather than replacing its frames. -/
theorem exists_hodge_subsequence_of_given_adapted_frames
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (g n) p i j) (chartGramOnE g₀ p i j))
    {z : E} (hz : z ∈ W)
    (b : ℕ → Fin 4 → TangentSpace I ((extChartAt I p).symm z))
    (hON : ∀ n i j, (g n).inner ((extChartAt I p).symm z) (b n i) (b n j) =
      if i = j then 1 else 0)
    (v₀ : TangentSpace I ((extChartAt I p).symm z))
    (hv : Tendsto (fun n => b n 0) atTop (𝓝 v₀)) :
    ∃ b₀ : Fin 4 → TangentSpace I ((extChartAt I p).symm z), ∃ k : ℕ → ℕ,
      StrictMono k ∧ Tendsto (b ∘ k) atTop (𝓝 b₀) ∧ b₀ 0 = v₀ ∧
      (∀ i j, g₀.inner ((extChartAt I p).symm z) (b₀ i) (b₀ j) =
        if i = j then 1 else 0) ∧
      Tendsto (fun n => pointwiseHorizontalHodgeMatrix (g (k n))
        ((extChartAt I p).symm z) (fun i => b (k n) i.succ)) atTop
        (𝓝 (pointwiseHorizontalHodgeMatrix g₀ ((extChartAt I p).symm z)
          (fun i => b₀ i.succ))) := by
  have hx := extChartAt_symm_mem_trivializationAt_baseSet p (hWt hz)
  have hmetric : ∀ i j : CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun n => (g n).inner ((extChartAt I p).symm z)
        (chartBasisFamily p hx i) (chartBasisFamily p hx j)) atTop
      (𝓝 (g₀.inner ((extChartAt I p).symm z)
        (chartBasisFamily p hx i) (chartBasisFamily p hx j))) := by
    intro i j
    simpa only [chartBasisFamily_apply, chartGramOnE, chartGramMatrix_apply] using
      tendsto_of_cInf (hgram i j) hz
  have hq := bilinear_tendsto_of_basis_coefficients (chartBasisFamily p hx)
    (fun n => (g n).inner ((extChartAt I p).symm z))
    (g₀.inner ((extChartAt I p).symm z)) hmetric
  have hq' : Tendsto (fun n => (g n).inner ((extChartAt I p).symm z)) atTop
      (𝓝 (sectionalPointMetricData g₀ ((extChartAt I p).symm z)).innerCLM) := by
    simpa only [sectionalPointMetricData_innerCLM] using hq
  obtain ⟨b₀, k, hk, hb, hbfirst, hbON⟩ :=
    exists_orthonormal_frame_subsequence_with_normal
      (sectionalPointMetricData g₀ ((extChartAt I p).symm z))
      (fun n => (g n).inner ((extChartAt I p).symm z)) hq' b hON
      (fun n => b n 0) v₀ hv (fun _ => rfl)
  refine ⟨b₀, k, hk, hb, hbfirst, hbON, ?_⟩
  apply pointwiseHorizontalHodgeMatrix_tendsto_of_smooth_metric_charts
    (fun n => g (k n)) g₀ p hW hWt (fun i j => (hgram i j).comp_subseq hk)
    isCompact_singleton (singleton_subset_iff.mpr hz) (fun _ => z)
    (fun _ => mem_singleton z) (mem_singleton z) tendsto_const_nhds
  intro i j
  have hbi := (tendsto_pi_nhds.mp hb) i.succ
  exact (((chartModelBasis E).coord j).toContinuousLinearMap.continuous.comp
    ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
      ((extChartAt I p).symm z)).continuous).continuousAt.tendsto.comp hbi

end ChartConvergence
end RicciFlow.VolumeDichotomy
