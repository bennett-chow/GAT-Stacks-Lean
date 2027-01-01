/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePropagator
import RicciFlow.Analysis.Heat.Evolving.OneFormEnergyBound
import RicciFlow.Geometry.Flow.RicciFlow.ScalarFamilyBounds
import RicciFlow.Analysis.Sobolev.CovariantCoreL2
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! The actual Hodge heat propagator extends uniquely to the geometric L²
spaces at its two endpoint metrics. No scalar or bundle kernel is assumed. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Flow RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- One constant controls the propagator between the actual geometric L²
norms of its endpoint metrics for every smooth initial covector. -/
theorem exists_oneFormHeatMap_L2_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : SmoothCcTensor (g s) 0 1,
      ‖compactCovariantTensor (g t)
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T))‖ ≤ B * ‖T‖ := by
  obtain ⟨C, _, hC⟩ := exists_scalar_bound_of_flow g (uniqueDiffOn_Icc hst)
    isCompact_Icc hg hflow
  refine ⟨Real.sqrt (Real.exp (C * (t - s))), Real.sqrt_nonneg _, fun T => ?_⟩
  let η := compactTensorToCovariant (g s) T
  let Z := compactCovariantTensor (g t) (oneFormHeatMap g hst hg hflow η)
  have hb := (oneFormHeatEvolution_isSolution g hst hg hflow η).integral_normSq_le_exp_mul
    (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩))
    (fun r hr x v w => (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2))
    (C := C) (fun r hr x => by linarith [(abs_le.mp (hC r ⟨hr.1.le, hr.2.le⟩ x)).1])
    ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  rw [oneFormHeatEvolution_initial] at hb
  have hout := integral_normSq_compactTensorToCovariant (g t) 1 Z
  rw [compactTensorToCovariant_compactCovariantTensor] at hout
  have hin := integral_normSq_compactTensorToCovariant (g s) 1 T
  change ‖Z‖ ≤ _
  have hsq : ‖Z‖ ^ 2 ≤ Real.exp (C * (t - s)) * ‖T‖ ^ 2 := by
    rw [← hout, ← hin]
    exact hb
  have h := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg Z), abs_of_nonneg (norm_nonneg T)] using h

private def coreHeatToL2 : SmoothCcTensor (g s) 0 1 →ₗ[ℝ] TensorL2 0 1 (g t) :=
  (SmoothCcTensor.toL2 (g := g t) (r := 0) (s := 1)).toLinearMap.comp
    (((compactTensorToCovariantEquiv (g t) 1).symm.toLinearMap.comp
      (oneFormHeatMap g hst hg hflow)).comp
        (compactTensorToCovariantEquiv (g s) 1).toLinearMap)

/-- The continuous L² propagator is the extension of the constructed
classical one-form heat map, using the proved geometric energy estimate. -/
def oneFormHeatL2 : TensorL2 0 1 (g s) →L[ℝ] TensorL2 0 1 (g t) :=
  let h := exists_oneFormHeatMap_L2_bound g hst hg hflow
  SmoothCcTensor.extendL2 ((coreHeatToL2 g hst hg hflow).mkContinuous h.choose
    (fun T => by
      change ‖SmoothCcTensor.toL2 (compactCovariantTensor (g t)
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T)))‖ ≤ _
      rw [SmoothCcTensor.norm_toL2]
      exact h.choose_spec.2 T))

/-- The L² extension agrees with the original propagator on every smooth
initial covector, using the canonical inclusions at the two endpoint metrics. -/
theorem oneFormHeatL2_toL2 (T : SmoothCcTensor (g s) 0 1) :
    oneFormHeatL2 g hst hg hflow (SmoothCcTensor.toL2 T) =
      SmoothCcTensor.toL2 (compactCovariantTensor (g t)
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T))) := by
  unfold oneFormHeatL2
  rw [SmoothCcTensor.extendL2_apply_toL2]
  rfl

/-- Every continuous L² map agreeing with the classical propagator on
smooth data is this extension. -/
theorem oneFormHeatL2_unique (A : TensorL2 0 1 (g s) →L[ℝ] TensorL2 0 1 (g t))
    (hA : ∀ T : SmoothCcTensor (g s) 0 1,
      A (SmoothCcTensor.toL2 T) = SmoothCcTensor.toL2 (compactCovariantTensor (g t)
        (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T)))) :
    A = oneFormHeatL2 g hst hg hflow := by
  ext U
  refine SmoothCcTensor.denseRange_toL2.induction_on U ?_ ?_
  · exact isClosed_eq A.continuous (oneFormHeatL2 g hst hg hflow).continuous
  · intro T
    rw [hA T, oneFormHeatL2_toL2]

end RicciFlow.Analysis.Heat.Evolving
