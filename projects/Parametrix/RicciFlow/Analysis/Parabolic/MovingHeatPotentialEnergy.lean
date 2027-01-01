/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingEnergyBounds
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Energy
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Actual scalar and Dirichlet energy identities for a signed heat potential -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
  (hg : MetricFamilySmoothOn D g) {V u : ℝ → M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
  (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry u) (D.regular ×ˢ univ))
  (hpde : ∀ x, HasDerivAt (fun s => u s x)
    (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) t)
include hg ht hu hpde

/-- The actual squared L2 norm has the signed heat-potential energy derivative,
including the volume derivative of the arbitrary moving metric. -/
theorem hasDerivAt_integral_sq_heat_potential (hV : Continuous (V t)) :
    HasDerivAt (fun s => ∫ x, (u s x) ^ 2 ∂riemannianVolumeMeasure I M (g s))
      (-2 * (∫ x, normGradSqFun (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) +
        ∫ x, (2 * V t x + metricVolumeRate g t x) * (u t x) ^ 2
          ∂riemannianVolumeMeasure I M (g t)) t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hL := (contMDiff_laplacian_leviCivita (g t) hs).continuous
  have hr : Continuous (metricVolumeRate g t) := continuousOn_univ.mp
    ((continuousOn_metricVolumeRate hg).comp (f := fun x : M => (t, x))
      (continuous_const.prodMk continuous_id).continuousOn
      (s := univ) (fun x _ => ⟨ht, mem_univ x⟩))
  have hLi : Integrable (fun x => u t x * laplacian (LeviCivita (g t)) (g t) (u t) x) μ :=
    (hs.continuous.mul hL).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hVi : Integrable (fun x => (2 * V t x + metricVolumeRate g t x) * (u t x) ^ 2) μ :=
    (((hV.const_mul 2).add hr).mul (hs.continuous.pow 2)).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular
    (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  have hf := first_var_joint (f := fun s x => (u s x) ^ 2)
    D.regular_isOpen ht hgram (hu.pow 2)
  refine hf.congr_deriv ?_
  have hgreen := integral_normGradSqFun_eq_integral_neg_laplacian_mul
    (g t) hs (HasCompactSupport.of_compactSpace _)
  have hGreen : (∫ x, u t x * laplacian (LeviCivita (g t)) (g t) (u t) x ∂μ) =
      -(∫ x, normGradSqFun (g t) (u t) x ∂μ) := by
    rw [hgreen, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  calc
    _ = ∫ x, 2 * (u t x * laplacian (LeviCivita (g t)) (g t) (u t) x) +
        (2 * V t x + metricVolumeRate g t x) * (u t x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [(hpde x).fun_pow 2 |>.deriv]
      unfold metricVolumeRate
      ring
    _ = _ := by
      rw [integral_add (hLi.const_mul 2) hVi, integral_const_mul, hGreen]
      ring

/-- The actual Dirichlet energy has the signed potential derivative and the
actual controlled geometric error; no energy inequality is assumed. -/
theorem hasDerivAt_integral_gradient_heat_potential
    (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t)) :
    HasDerivAt (fun s => ∫ x, normGradSqFun (g s) (u s) x
      ∂riemannianVolumeMeasure I M (g s))
      (-2 * (∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2
        ∂riemannianVolumeMeasure I M (g t)) +
        2 * (∫ x, (-laplacian (LeviCivita (g t)) (g t) (u t) x) * (V t x * u t x)
          ∂riemannianVolumeMeasure I M (g t)) +
        ∫ x, dirichletMetricError g u t x ∂riemannianVolumeMeasure I M (g t)) t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hL := contMDiff_laplacian_leviCivita (g t) hs
  have hh := hasDerivAt_integral_gradient_energy hg ht hu (hL.add (hV.mul hs)) hpde
  refine hh.congr_deriv ?_
  have hi₁ : Integrable (fun x => (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2) μ :=
    (hL.continuous.pow 2).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x => (-laplacian (LeviCivita (g t)) (g t) (u t) x) *
      (V t x * u t x)) μ :=
    (hL.continuous.neg.mul (hV.continuous.mul hs.continuous)).integrable_of_hasCompactSupport
      (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) *
      laplacian (LeviCivita (g t)) (g t) (u t) x ∂μ) =
      (∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 ∂μ) -
      ∫ x, (-laplacian (LeviCivita (g t)) (g t) (u t) x) * (V t x * u t x) ∂μ := by
    calc
      _ = ∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 -
          (-laplacian (LeviCivita (g t)) (g t) (u t) x) * (V t x * u t x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = _ := integral_sub hi₁ hi₂
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [he]
  ring

end RicciFlow.Analysis.Parabolic
