/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeDensity
import DifferentialGeometry.Geometry.Metric.Conformal.Curvature
import DifferentialGeometry.Geometry.Metric.Conformal.Laplacian
import DifferentialGeometry.Analysis.Integration.Measure.Conformal

/-!
# Logarithmic volume density on an actual conformal flat surface flow

The Ricci equation makes the actual logarithmic volume density a heat solution.
The same kernel therefore transports that logarithm from its original reference.
No heat equation for the factor is assumed; no bound or candidate flow is produced.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- In dimension two the actual Ricci equation supplies the heat equation for
twice the conformal exponent, the logarithm of the Riemannian volume density.
Only interior derivatives are asserted; both closed time faces are retained. -/
theorem conformal_logDensity_isHeatSolution
    (g₀ : SmoothRiemannianMetric I M) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    {a b : ℝ} (hab : a < b) (hn : Module.finrank ℝ E = 2)
    (hflat : ∀ x, scalarCurv g₀ x = 0)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hflow : IsRicciFlowOn (fun t => conformalMetric g₀ (u t)) (Icc a b)) :
    IsHeatSolution (fun t => conformalMetric g₀ (u t)) a b
      (fun x => 2 * u a x) (fun t x => 2 * u t x) := by
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D :=
    { base.metric := fun t => conformalMetric g₀ (u t) }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  refine ⟨continuousOn_const.mul hu, ?_, ?_, fun _ => rfl⟩
  · intro t _
    exact (contMDiff_const.mul (u t).contMDiff).of_le (by simp)
  · intro t ht x
    have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
    have hd := hasDerivAt_chartDensity_of_isSolutionOn S hS ht x hx
    have hpos : 0 < chartDensity (S.base.metric t) x x := chartDensity_pos _ _ hx
    have hlog := hd.log hpos.ne'
    have heq : (fun r => Real.log (chartDensity (S.base.metric r) x x)) =
        fun r => 2 * u r x + Real.log (chartDensity g₀ x x) := by
      funext r
      change Real.log (chartDensity (conformalMetric g₀ (u r)) x x) = _
      rw [chartDensity_conformalMetric, hn]
      norm_num only [Nat.cast_ofNat]
      rw [Real.log_mul (Real.exp_ne_zero _) (chartDensity_pos g₀ x hx).ne', Real.log_exp]
    rw [heq] at hlog
    have hw : HasDerivAt (fun r => 2 * u r x) (-S.scalar t x) t := by
      convert hlog.sub_const (Real.log (chartDensity g₀ x x)) using 1
      · funext r
        ring
      · field_simp
    have hscalar : S.scalar t x = scalarCurv (conformalMetric g₀ (u t)) x := by
      exact metricScalar_eq_scal _ _
    have hlap : laplacian (LeviCivita g₀) g₀ (fun y => 2 * u t y) x =
        2 * laplacian (LeviCivita g₀) g₀ (u t) x := by
      exact laplacian_const_smul (LeviCivita g₀) g₀ 2
        ((u t).contMDiff.mdifferentiable (by simp))
        ((gradientFun_smooth g₀ (u t).contMDiff).mdifferentiable (by simp) x)
    have hu2 : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => 2 * u t y) :=
      (contMDiff_const.mul (u t).contMDiff).of_le (by simp)
    convert hw using 1
    dsimp only [sliceLaplacian]
    rw [hscalar, scalarCurv_conformalMetric_of_finrank_eq_two g₀ (u t) hn x,
      hflat x, laplacian_conformalMetric_of_finrank_eq_two g₀ (u t) hn
        hu2.contMDiffAt, hlap]
    ring

variable [CompactSpace M]

/-- The same actual kernel transports the original-source logarithmic density,
including the terminal face and the equal-time Dirac case. -/
theorem kernelEvolution_conformal_logDensity
    (g₀ : SmoothRiemannianMetric I M) (u : ℝ → C^∞⟮I, M; ℝ⟯)
    {a b s t : ℝ} (hn : Module.finrank ℝ E = 2)
    (hflat : ∀ x, scalarCurv g₀ x = 0)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hflow : IsRicciFlowOn (fun r => conformalMetric g₀ (u r)) (Icc a b))
    {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel (fun r => conformalMetric g₀ (u r)) a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    kernelEvolution (fun r => conformalMetric g₀ (u r)) K s
      (fun y => 2 * u s y) t x = 2 * u t x := by
  rcases hst.eq_or_lt with rfl | hst
  · exact kernelEvolution_self _ _ _ _ _
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left has
  have hheat := conformal_logDensity_isHeatSolution g₀ u (hst.trans_le htb) hn hflat
    (hu.mono (prod_mono_left hsub)) (hflow.mono hsub)
  exact (hK.uniqueContinuousData s ⟨has, hst.trans_le htb⟩ _
    (continuous_const.mul (u s).contMDiff.continuous) _ hheat t ⟨hst.le, htb⟩ x).symm

end RicciFlow.Geometry.Flow
