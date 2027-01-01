/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Analysis.Parabolic.AdjointPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-! The integrated energy identity for actual one-form heat under Ricci
flow. Both the cotangent metric and the Riemannian volume are differentiated. -/

noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The geometric L² energy is continuous through both time endpoints. -/
theorem IsOneFormHeatSolution.continuousOn_integral_normSq
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) :
    ContinuousOn (fun r => ∫ x, normSq0S (g r) x 1 (alpha r x)
      ∂riemannianVolumeMeasure I M (g r)) (Icc s t) := by
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun x i j => (chartGramMatrix_joint_contMDiffOn g (Icc s t) hg x i j).continuousOn)
    (fun r x => normSq0S (g r) x 1 (alpha r x))
    (normSq_covariant_family_contMDiffOn g (fun r x => alpha r x) hg ha.smooth).continuousOn
    isCompact_univ
  intro r _ x hx
  exact False.elim (hx (mem_univ x))

/-- The actual geometric L² energy loses twice the covariant Dirichlet
energy and has the scalar-curvature term from the evolving volume measure. -/
theorem IsOneFormHeatSolution.hasDerivAt_integral_normSq
    {g : ℝ → SmoothRiemannianMetric I M} {s t r : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha) (hr : r ∈ Ioo s t)
    (hflow : ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun a => (g a).inner x v w) (-2 * ricciTensor (g r) x v w) r) :
    HasDerivAt (fun a => ∫ x, normSq0S (g a) x 1 (alpha a x)
        ∂riemannianVolumeMeasure I M (g a))
      (-2 * (∫ x, normSq0S (g r) x 2 (metricNabla0S (g r) (alpha r) x)
        ∂riemannianVolumeMeasure I M (g r)) -
        ∫ x, metricScalarAt (g r) x * normSq0S (g r) x 1 (alpha r x)
          ∂riemannianVolumeMeasure I M (g r)) r := by
  let μ := riemannianVolumeMeasure I M (g r)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g r)
  let N := fun a x => normSq0S (g a) x 1 (alpha a x)
  let U : C^∞⟮I, M; ℝ⟯ := ⟨N r, normSq0S_smooth (g r) (alpha r)⟩
  let Q := fun x => normSq0S (g r) x 2 (metricNabla0S (g r) (alpha r) x)
  have hN := normSq_covariant_family_contMDiffOn g (fun a x => alpha a x) hg ha.smooth
  have hraw := first_var_joint (f := N) isOpen_Ioo hr
    (fun x i j => (chartGramMatrix_joint_contMDiffOn g (Icc s t) hg x i j).mono
      (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩))
    (hN.mono (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩))
  have hzero : (∫ x, ΔG (g r) U x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_compact (g r) (gradG (g r) U)
  have hL : Integrable (fun x => ΔG (g r) U x) μ :=
    (Δ_g_contMDiff (g r) U).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQ : Integrable Q μ :=
    Continuous.integrable_of_hasCompactSupport
      (normSq0S_smooth (g r) (metricNabla0S (g r) (alpha r))).continuous
      (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (fun x => metricScalarAt (g r) x * N r x) μ :=
    Continuous.integrable_of_hasCompactSupport
      ((metricScalar_smooth (g r)).continuous.mul U.contMDiff.continuous)
      (HasCompactSupport.of_compactSpace _)
  apply hraw.congr_deriv
  change (∫ x, deriv (fun a => N a x) r +
    (1 / 2) * traceTimeDerivMetric I g r x * N r x ∂μ) = _
  calc
    _ = ∫ x, (ΔG (g r) U x - 2 * Q x) - metricScalarAt (g r) x * N r x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [(oneForm_heat_norm_evolution g alpha (hflow x) (ha.equation r hr x)).deriv,
        traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hflow x]
      dsimp only [U, N, Q]
      ring
    _ = _ := by
      change (∫ x, ((fun y => ΔG (g r) U y) - fun y => 2 * Q y) x -
        (fun y => metricScalarAt (g r) y * N r y) x ∂μ) = _
      rw [integral_sub (hL.sub (hQ.const_mul 2)) hR]
      simp only [Pi.sub_apply]
      rw [integral_sub hL (hQ.const_mul 2), integral_const_mul, hzero]
      dsimp only [Q, N, μ]
      ring

end RicciFlow.Analysis.Heat.Evolving
