/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Compact entropy transport along a splitting trajectory

Bamler III v2, RF-30-arxiv-2.tex, proof of `Thm_limit_from_strong_splitting`,
`eq_fsetaefs`. The trajectory parameter is spatial, not Ricci-flow time, so
its derivative does not differentiate the earlier slice's volume measure.
The convention ∂s u = -⟨∇u,∇y⟩ gives a positive cutoff flux.
No completeness or globally defined translation flow is assumed here.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Spatial kernel transport passes to every differentiable scalar profile,
in particular to a smooth truncated entropy density. -/
theorem splittingTrajectory_profile_transport
    (g : SmoothRiemannianMetric I M) (y : M → ℝ) (K : ℝ → M → ℝ)
    (Φ : ℝ → ℝ) (s : ℝ) (x : M)
    (ht : DifferentiableAt ℝ (fun r => K r x) s)
    (hx : MDifferentiableAt I 𝓘(ℝ, ℝ) (K s) x)
    (hΦ : DifferentiableAt ℝ Φ (K s x))
    (htransport : deriv (fun r => K r x) s =
      -g.inner x (gradientFun g (K s) x) (gradientFun g y x)) :
    deriv (fun r => Φ (K r x)) s +
      g.inner x (gradientFun g (fun z => Φ (K s z)) x) (gradientFun g y x) = 0 := by
  have hd : deriv (fun r => Φ (K r x)) s =
      deriv Φ (K s x) * deriv (fun r => K r x) s := by
    simpa only [Function.comp_def] using (hΦ.hasDerivAt.comp s ht.hasDerivAt).deriv
  rw [hd, gradientFun_comp g hΦ hx, htransport]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The derivative of a compact pairing is the actual cutoff flux.
This is valid on an incomplete earlier regular slice. -/
theorem splittingTrajectory_compact_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M) (y : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y)
    (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0)
    (J : Set ℝ) (hJ : IsOpen J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hcχ : HasCompactSupport χ)
    {s : ℝ} (hs : s ∈ J)
    (htransport : ∀ x, deriv (fun r => u r x) s =
      -g.inner x (gradientFun g (u s) x) (gradientFun g y x)) :
    HasDerivAt (fun r => ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g)
      (∫ x, u s x * g.inner x (gradientFun g χ x) (gradientFun g y x)
        ∂riemannianVolumeMeasure I M g) s := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D := fun (v : M → ℝ) x =>
    g.inner x (gradientFun g v x) (gradientFun g y x)
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs,mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have cont {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) : Continuous (D v) :=
    WithBoundary.continuous_g_inner_gradFun_gradFun g hv hy
  have hDc : HasCompactSupport (D χ) := by
    apply hcχ.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hn
    have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hn)).2
    exact hx (by dsimp only [D]; rw [hz]; simp)
  have hi : Integrable (fun x => χ x * D (u s) x) μ :=
    (hχ.continuous.mul (cont hus)).integrable_of_hasCompactSupport hcχ.mul_right
  have hj : Integrable (fun x => u s x * D χ x) μ :=
    (hus.continuous.mul (cont hχ)).integrable_of_hasCompactSupport hDc.mul_left
  have hg := integral_gradient_pairing_eq_neg_laplacian_of_compact_left g
    (hχ.mul hus) hy hcχ.mul_right
  have hp (x : M) : D (fun z => χ z * u s z) x =
      χ x * D (u s) x + u s x * D χ x := by
    dsimp only [D]
    rw [gradientFun_mul g (hχ.mdifferentiable (by simp) x) (hus.mdifferentiable (by simp) x)]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  change (∫ x, D (fun z => χ z * u s z) x ∂μ) = _ at hg
  simp only [hharm,mul_zero,integral_zero,neg_zero] at hg
  simp_rw [hp] at hg
  rw [integral_add hi hj] at hg
  have hd := hasDerivAt_integral_mul_compact_support hJ μ (Function.uncurry u) hu
    χ hχ.continuous hcχ hs
  have he : (∫ x, χ x * deriv (fun r => u r x) s ∂μ) =
      ∫ x, u s x * D χ x ∂μ := by
    calc
      _ = -(∫ x, χ x * D (u s) x ∂μ) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with x
        rw [htransport]
        ring
      _ = _ := by linarith only [hg]
  exact he ▸ hd

end RicciFlow.VolumeDichotomy.Closing
