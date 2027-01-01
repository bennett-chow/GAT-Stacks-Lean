/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.BackwardMeanValue
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Backward mean value for the actual evolving kernel -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩




/-- The actual earlier kernel density obeys backward mean value, through the
original initial time. Its conjugate potential is the actual volume rate;
the absolute trace bound supplies both the potential and reversed-volume costs. -/
theorem kernel_backward_mean_value
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x o : M)
    {r Λ θ S H₀ : ℝ} (hr : 0 < r) (hscale : r ^ 2 ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s + 4 * r ^ 2 < t) (htb : t ≤ b)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (hlower : ∀ v ∈ Icc s (s + 4 * r ^ 2), ∀ y ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I y, q.inner y w w ≤ Λ * (g v).inner y w w)
    (hupper : ∀ v ∈ Icc s (s + 4 * r ^ 2), ∀ y ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I y, (g v).inner y w w ≤ Λ * q.inner y w w)
    (hvol : ∀ v ∈ Ioo s (s + 4 * r ^ 2), ∀ y ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g v y| ≤ θ) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    K x t o s ≤ (Real.exp (4 * (θ + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
        (∫ v in s..(s + 4 * r ^ 2), ∫ y in riemannianBallOf q o (2 * r), K x t y v
          ∂riemannianVolumeMeasure I M (g v)) := by
  have hgap : s < t := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hst
  let :=  hkernel.preconnectedSpace (lt_of_le_of_lt has (lt_of_lt_of_le hgap htb))
  have hwin : Icc s (s + 4 * r ^ 2) ⊆ Icc a b := by
    intro v hv
    constructor <;> linarith [hv.1, hv.2]
  have hg' := hg.mono hwin
  let u := fun v y => K x t y v
  let du := fun v y => -laplacian (LeviCivita (g v)) (g v) (u v) y -
    ((1 / 2) * traceTimeDerivMetric I g v y) * u v y
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc s (s + 4 * r ^ 2) ×ˢ univ) :=
    (hkernel.smooth.contMDiffOn_fixed_pole htb x).mono
      (fun z hz => ⟨⟨le_trans has hz.1.1, lt_of_le_of_lt hz.1.2 hst⟩, hz.2⟩)
  have hu0 (v : ℝ) (hv : v ∈ Icc s (s + 4 * r ^ 2)) (y : M) : 0 ≤ u v y :=
    (hkernel.positive v t (le_trans has hv.1) (lt_of_le_of_lt hv.2 hst) htb x y).le
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => chartGramMatrix (g z.1) α z.2 i j)
        (Ioo s (s + 4 * r ^ 2) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    chartGramMatrix_joint_contMDiffOn g _
      (hg'.contMDiffOn.mono (prod_mono Ioo_subset_Icc_self le_rfl)) α i j
  have htrace : ContinuousOn (fun z : ℝ × M => traceTimeDerivMetric I g z.1 z.2)
      (Ioo s (s + 4 * r ^ 2) ×ˢ univ) :=
    continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn isOpen_Ioo hgram
  have hlap := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg'.contMDiffOn hu).continuousOn.mono (prod_mono Ioo_subset_Icc_self le_rfl)
  have hdu : ContinuousOn (Function.uncurry du) (Ioo s (s + 4 * r ^ 2) ×ˢ univ) :=
    hlap.neg.sub ((htrace.const_mul (1 / 2)).mul
      (hu.continuousOn.mono (prod_mono Ioo_subset_Icc_self le_rfl)))
  have hd (v : ℝ) (hv : v ∈ Ioo s (s + 4 * r ^ 2)) (y : M) :
      HasDerivAt (fun w => u w y) (du v y) v := by
    have he := (hkernel.adjoint v t (le_trans has hv.1.le)
      (lt_trans hv.2 hst) htb x y) |>.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt has hv.1) (lt_trans hv.2 hst))
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      (show v ∈ Ioo a b from ⟨lt_of_le_of_lt has hv.1,
        lt_of_lt_of_le (lt_trans hv.2 hst) htb⟩)] at he
    exact he
  apply standard_scale_backward_mean_value q g n hn o hr hscale hΛ hθ hθ hS hg'
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (2 * r)).isCompact
      hsob u du hu hdu hd hu0
    hlower hupper
  · intro v hv y hy
    have hb := mul_le_mul_of_nonneg_right (abs_le.mp (hvol v hv y hy)).2
      (hu0 v (Ioo_subset_Icc_self hv) y)
    dsimp only [du]
    linarith only [hb]
  · intro v hv y hy
    exact (abs_le.mp (hvol v hv y hy)).1

end RicciFlow.Analysis.Heat.Evolving
