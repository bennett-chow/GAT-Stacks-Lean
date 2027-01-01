/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedExpectation
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-!
# Exact weighted scalar-curvature evolution in Bamler III

A direct calculation for the tilted conjugate measure simplifies the equality
in `eq_int_tauR_computation`. The gradient cross terms are already included
in the actual tilted-density adjoint equation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact physical-time derivative of the exponentially weighted `τR`
expectation, at arbitrary positive backward scale and for any real exponent. -/
theorem integral_exp_kernelPotential_tau_scalar_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (α : ℝ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let R := fun r => metricScalarAt (S.base.metric r)
    HasDerivAt (fun r => ∫ x, ((T - r) * R r x) * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, ((α * (Module.finrank ℝ E : ℝ) / 2 - 1) * R t x +
        2 * (T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) -
        α * (T - t) * (R t x) ^ 2 +
        (α ^ 2 - α) * (T - t) * R t x * normGradSqFun (S.base.metric t) (f t) x) *
          Real.exp (α * f t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo a T ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans_le hTb⟩, hq.2⟩)
  have hR := RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric_normed
    S.base.metric hgs
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => (T - q.1) * metricScalarAt (S.base.metric q.1) q.2)
      (Ioo a T ×ˢ univ) := (contMDiffOn_const.sub contMDiffOn_fst).mul hR
  have hd := integral_exp_kernelPotential_test_hasDerivAt S hS hflow hg hK ht hTb p α
    (ψ := fun r x => (T - r) * metricScalarAt (S.base.metric r) x) hψ
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  have hRt : HasDerivAt (fun r => metricScalarAt (S.base.metric r) x)
      (sliceLaplacian S.base.metric t (metricScalarAt (S.base.metric t)) x +
        2 * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) t := by
    have hh := (scalar_curvature_evolution S hS ⟨t, hflow ht⟩ x).hasDerivAt
      (J.regular_mem_nhds (hflow ht))
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, laplacianAt, flowG,
      SolutionFamily.connection, SolutionFamily.metric, sliceLaplacian,
      LeviCivita_eq_leviCivitaConnectionOfMetric, SolutionOn.ricci,
      SolutionFamily.ricci_apply, SolutionFamily.ricciAt, SolutionOn.family] using! hh
  have hτR := ((hasDerivAt_id t).const_sub T).mul hRt
  have hs := metricScalar_smooth (S.base.metric t)
  have hl : sliceLaplacian S.base.metric t
      (fun y => (T - t) * metricScalarAt (S.base.metric t) y) x =
      (T - t) * sliceLaplacian S.base.metric t (metricScalarAt (S.base.metric t)) x :=
    laplacian_const_smul (LeviCivita (S.base.metric t)) (S.base.metric t) (T - t)
      (hs.mdifferentiable (by simp))
      ((gradFun_contMDiff_total (S.base.metric t) hs).mdifferentiableAt (by simp))
  erw [hτR.deriv, hl]
  dsimp only [id_eq]
  field_simp [(sub_pos.mpr ht.2).ne']
  ring

end RicciFlow.Bamler.Structure
