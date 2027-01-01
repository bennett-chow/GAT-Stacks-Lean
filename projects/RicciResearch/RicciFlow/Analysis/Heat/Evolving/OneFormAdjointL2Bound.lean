/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointUniqueness
import RicciFlow.Analysis.Heat.Evolving.HodgeL2NormEstimate
import RicciFlow.Analysis.Sobolev.CovariantMetricFamilyL2

/-! Actual backward adjoint heat has uniform geometric L² bounds, obtained
from the forward propagator and the proved Hilbert-adjoint identity. -/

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

include hst hg hflow

/-- Backward adjoint heat obeys the same endpoint L² norm bound as the
forward propagator, with the two endpoint metrics in reversed order. -/
theorem IsOneFormAdjointHeatSolution.norm_initial_le_exp_mul
    {beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (hb : IsOneFormAdjointHeatSolution g s t beta) {C : ℝ}
    (hR : ∀ r ∈ Ioo s t, ∀ x, -C ≤ metricScalarAt (g r) x) :
    ‖compactCovariantTensor (g s) (beta s)‖ ≤
      Real.sqrt (Real.exp (C * (t - s))) * ‖compactCovariantTensor (g t) (beta t)‖ := by
  rw [← SmoothCcTensor.norm_toL2, hb.toL2_initial_eq_adjoint g hst hg hflow]
  have h := (oneFormHeatL2 g hst hg hflow).adjoint.le_opNorm
    (SmoothCcTensor.toL2 (compactCovariantTensor (g t) (beta t)))
  rw [LinearIsometryEquiv.norm_map, SmoothCcTensor.norm_toL2] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (oneFormHeatL2_norm_le_of_scalar_lower_bound g hst hg hflow hR) (norm_nonneg _))

/-- One constant controls all times and all classical backward adjoint
solutions in a fixed reference L² norm, in terms of the terminal datum. -/
theorem exists_oneFormAdjointSolution_reference_L2_bound
    (q : SmoothRiemannianMetric I M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      IsOneFormAdjointHeatSolution g s t beta → ∀ r ∈ Icc s t,
        ‖compactCovariantTensor q (beta r)‖ ≤ B * ‖compactCovariantTensor (g t) (beta t)‖ := by
  have hgt : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ) :=
    hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  have hfamily := metricFamilySmoothOn_of_contMDiffOn
    (RealTimeInterval.closed s t hst.le) g hgt
  have hcont := metricTensor_cont_restrict_of_metricFamilySmoothOn g hfamily
    (Subset.rfl : Icc s t ⊆ Icc s t)
  obtain ⟨D, hD, hmetric⟩ := exists_uniform_norm_tensorCoreMetricEquiv_le
    g isCompact_Icc hcont q 1
  obtain ⟨C, hC, hscalar⟩ := exists_scalar_bound_of_flow g (uniqueDiffOn_Icc hst)
    isCompact_Icc hg hflow
  let B := Real.sqrt (Real.exp (C * (t - s)))
  have hB : 1 ≤ B := by
    have h := Real.sqrt_le_sqrt (Real.one_le_exp (mul_nonneg hC (sub_pos.mpr hst).le))
    simpa only [Real.sqrt_one] using h
  refine ⟨D * B, mul_nonneg hD (Real.sqrt_nonneg _), fun beta hb r hr => ?_⟩
  have hn : ‖compactCovariantTensor (g r) (beta r)‖ ≤
      B * ‖compactCovariantTensor (g t) (beta t)‖ := by
    rcases hr.2.eq_or_lt with he | hrt
    · subst r
      exact le_mul_of_one_le_left (norm_nonneg _) hB
    have hsub : Icc r t ⊆ Icc s t := fun _ hz => ⟨hr.1.trans hz.1, hz.2⟩
    have hf' : ∀ u ∈ Icc r t, ∀ x (v w : TangentSpace I x),
        HasDerivWithinAt (fun a => (g a).inner x v w)
          (-2 * ricciTensor (g u) x v w) (Icc r t) u :=
      fun u hu x v w => (hflow u (hsub hu) x v w).mono hsub
    have hbnd := (hb.restrict hr.1 le_rfl).norm_initial_le_exp_mul g hrt
      (hg.mono (prod_mono Subset.rfl hsub)) hf' (C := C)
      (fun a ha x => by
        have hc := (abs_le.mp (hscalar a (hsub ⟨ha.1.le, ha.2.le⟩) x)).1
        linarith)
    apply hbnd.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.sqrt_le_sqrt
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 t) hC
  have hchange := (hmetric r hr).2 (compactCovariantTensor (g r) (beta r))
  change ‖compactCovariantTensor q (beta r)‖ ≤ D * ‖compactCovariantTensor (g r) (beta r)‖
    at hchange
  exact hchange.trans ((mul_le_mul_of_nonneg_left hn hD).trans_eq (by ring))

end RicciFlow.Analysis.Heat.Evolving
