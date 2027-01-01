/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.ForcedMeanValue
import RicciFlow.Geometry.Operator.HeatHessianSubsolution
import RicciFlow.Geometry.Operator.HeatHessianNormSmooth
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual heat Hessian square mean value -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Hessian square satisfies geometric mean value from a local
full-curvature bound. No Hessian, curvature derivative or energy bound is assumed. -/
theorem heat_hessian_square_mean_value
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {a b d : ℝ} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (o : M) {r Λ κ θ B H₀ : ℝ}
    (hr : 0 < r) (had : a < d - 4 * r ^ 2) (hdb : d < b)
    (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hRm : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B)
    (hlower : ∀ t ∈ Icc (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    let Q := fun t x => chartHessFrobeniusSq (g t) (u t) x
    ENNReal.ofReal (Q d o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) ((4 * (Module.finrank ℝ E : ℝ) ^ 4 * B + 1) * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (d - 4 * r ^ 2) d, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (Q t x) ∂riemannianVolumeMeasure I M (g t)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  have hsub : Icc (d - 4 * r ^ 2) d ⊆ Ioo a b :=
    fun _ ht => ⟨had.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hQ := (RicciFlow.Geometry.Operator.contMDiffOn_heat_hessianFrobeniusSq
    g hflow u hu heq).mono (prod_mono_left hsub)
  have hC : (1 : ℝ) ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 4 * B + 1 := by
    have hp : 0 ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 4 * B := by positivity
    linarith
  have hQ0 (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ chartHessFrobeniusSq (g t) (u t) x := by
    exact chartHessFrobeniusSq_nonneg (g t)
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)) x
  simpa only [zero_add] using geometric_forced_mean_value q hc hn g o hr hscale hΛ hκ hθ
    hC (le_refl (0 : ℝ)) hRic
    (hflow.metric_local_extension.mono (hsub.trans Ioo_subset_Icc_self))
    (fun t x => chartHessFrobeniusSq (g t) (u t) x)
    (hQ.congr (fun _ _ => rfl)) (fun t ht x _ => hQ0 t (hsub ht) x)
    hlower hupper
    (fun t ht x hx => by
      have hb := RicciFlow.Geometry.Operator.heat_hessian_square_subsolution
        g hflow u hu heq (hsub (Ioo_subset_Icc_self ht)) x (hRm t ht x hx)
      have h0 := hQ0 t (hsub (Ioo_subset_Icc_self ht)) x
      linarith) hvol

end RicciFlow.Analysis.Parabolic
