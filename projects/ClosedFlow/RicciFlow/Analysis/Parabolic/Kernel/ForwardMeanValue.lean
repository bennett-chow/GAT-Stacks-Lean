/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.StandardScaleMeanValue
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Forward mean value for the actual evolving kernel -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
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



/-- The actual evolving kernel obeys forward mean value on every closed
positive-gap cylinder, including the original final time. All derivative and
regularity premises are produced from the unchanged kernel contract. -/
theorem kernel_forward_mean_value
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (o y : M)
    {r Λ θ S H₀ : ℝ} (hr : 0 < r) (hscale : r ^ 2 ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s < t - 4 * r ^ 2) (htb : t ≤ b)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (hlower : ∀ v ∈ Icc (t - 4 * r ^ 2) t, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g v).inner x w w)
    (hupper : ∀ v ∈ Icc (t - 4 * r ^ 2) t, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g v).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ v ∈ Ioo (t - 4 * r ^ 2) t, ∀ x ∈ riemannianBallOf q o (2 * r),
      (1 / 2) * traceTimeDerivMetric I g v x ≤ θ) :
    let A := max 1 ((Real.sqrt (Λ ^ Module.finrank ℝ E) * Λ) *
      (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ Module.finrank ℝ E))
    let B := max 1 ((9 / 2 : ℝ) * S)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    K o t y s ≤ (Real.exp (4 * (0 + θ) * H₀) * D ^ 2 * F ^ 2 *
      Real.sqrt (Λ ^ Module.finrank ℝ E)) /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) *
        (∫ v in (t - 4 * r ^ 2)..t, ∫ x in riemannianBallOf q o (2 * r), K x v y s
          ∂riemannianVolumeMeasure I M (g v)) := by
  have hgap : s < t := lt_of_lt_of_le hst (sub_le_self _ (by positivity))
  let :=  hkernel.preconnectedSpace (lt_of_le_of_lt has (lt_of_lt_of_le hgap htb))
  have hwin : Icc (t - 4 * r ^ 2) t ⊆ Icc a b := by
    intro v hv
    constructor <;> linarith [hv.1, hv.2]
  have hg' := hg.mono hwin
  let u := fun v x => K x v y s
  let du := fun v x => laplacian (LeviCivita (g v)) (g v) (u v) x
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (t - 4 * r ^ 2) t ×ˢ univ) :=
    (hkernel.smooth.contMDiffOn_fixed_earlier_pole has y).mono
      (fun z hz => ⟨⟨lt_of_lt_of_le hst hz.1.1, le_trans hz.1.2 htb⟩, hz.2⟩)
  have hdu : ContinuousOn (Function.uncurry du) (Ioo (t - 4 * r ^ 2) t ×ˢ univ) :=
    (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
      g hg'.contMDiffOn hu).continuousOn.mono (prod_mono Ioo_subset_Icc_self le_rfl)
  have hd (v : ℝ) (hv : v ∈ Ioo (t - 4 * r ^ 2) t) (x : M) :
      HasDerivAt (fun w => u w x) (du v x) v :=
    (hkernel.forward s v has (lt_trans hst hv.1) (le_trans hv.2.le htb) x y).hasDerivAt
      (Icc_mem_nhds (lt_trans hst hv.1) (lt_of_lt_of_le hv.2 htb))
  exact standard_scale_nonnegative_mean_value q g n hn o hr hscale hΛ hθ (le_refl 0) hS
    hg' (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (2 * r)).isCompact
      hsob u du hu hdu hd
    (fun v hv x => (hkernel.positive s v has (lt_of_lt_of_le hst hv.1)
      (le_trans hv.2 htb) x y).le) hlower hupper (fun v _ x _ => by simp [du]) hvol

end RicciFlow.Analysis.Heat.Evolving
