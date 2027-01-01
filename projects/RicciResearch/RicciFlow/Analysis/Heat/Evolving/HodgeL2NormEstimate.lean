/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Propagator

/-! An explicit operator-norm bound for the actual L² Hodge propagator,
with the scalar-curvature constant fixed independently of the initial data. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- A lower scalar-curvature bound controls the L² operator norm between
its two actual endpoint metrics. -/
theorem oneFormHeatL2_norm_le_of_scalar_lower_bound
    (g : ℝ → SmoothRiemannianMetric I M) {s t C : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    (hR : ∀ r ∈ Ioo s t, ∀ x, -C ≤ metricScalarAt (g r) x) :
    ‖oneFormHeatL2 g hst hg hflow‖ ≤ Real.sqrt (Real.exp (C * (t - s))) := by
  let H := oneFormHeatL2 g hst hg hflow
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro U
  refine SmoothCcTensor.denseRange_toL2.induction_on U ?_ ?_
  · exact isClosed_le (H.continuous.norm) (continuous_const.mul continuous_norm)
  · intro T
    rw [oneFormHeatL2_toL2, SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2]
    let η := compactTensorToCovariant (g s) T
    let Z := compactCovariantTensor (g t) (oneFormHeatMap g hst hg hflow η)
    have hb := (oneFormHeatEvolution_isSolution g hst hg hflow η).integral_normSq_le_exp_mul
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩))
      (fun r hr x v w => (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) hR
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
    rw [oneFormHeatEvolution_initial] at hb
    have hout := integral_normSq_compactTensorToCovariant (g t) 1 Z
    rw [compactTensorToCovariant_compactCovariantTensor] at hout
    have hin := integral_normSq_compactTensorToCovariant (g s) 1 T
    have hsq : ‖Z‖ ^ 2 ≤ Real.exp (C * (t - s)) * ‖T‖ ^ 2 := by
      rw [← hout, ← hin]
      exact hb
    have h := Real.sqrt_le_sqrt hsq
    simpa only [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg Z), abs_of_nonneg (norm_nonneg T)] using h

end RicciFlow.Analysis.Heat.Evolving
