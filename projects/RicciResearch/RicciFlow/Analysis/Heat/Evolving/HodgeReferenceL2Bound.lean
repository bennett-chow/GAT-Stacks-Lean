/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePropagator
import RicciFlow.Analysis.Heat.Evolving.OneFormEnergyBound
import RicciFlow.Geometry.Flow.RicciFlow.ScalarFamilyBounds
import RicciFlow.Analysis.Sobolev.CovariantCoreL2
import RicciFlow.Analysis.Sobolev.CovariantMetricFamilyL2

/-! A uniform geometric L² estimate for the actual Hodge evolution in a
fixed reference metric, on the entire closed time interval. -/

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

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

/-- A single constant controls all times and all smooth initial data in
a fixed reference L² norm. It is obtained from scalar-curvature energy
comparison and uniform comparison of the evolving geometric L² norms. -/
theorem exists_oneFormHeatEvolution_reference_L2_bound
    (q : SmoothRiemannianMetric I M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η : Tensor0SField (I := I) (M := M) ∞ 1,
      ∀ r ∈ Icc 0 b,
        ‖compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r)‖ ≤
          B * ‖compactCovariantTensor (g 0) η‖ := by
  have hgt : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc 0 b ×ˢ univ) :=
    hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  have hfamily := metricFamilySmoothOn_of_contMDiffOn
    (RealTimeInterval.closed 0 b hb.le) g hgt
  have hcont := metricTensor_cont_restrict_of_metricFamilySmoothOn g hfamily
    (Subset.rfl : Icc 0 b ⊆ Icc 0 b)
  obtain ⟨D, hD, hmetric⟩ := exists_uniform_norm_tensorCoreMetricEquiv_le
    g isCompact_Icc hcont q 1
  obtain ⟨C, hC, hscalar⟩ := exists_scalar_bound_of_flow g (uniqueDiffOn_Icc hb)
    isCompact_Icc hg hflow
  refine ⟨D * Real.sqrt (Real.exp (C * b)), mul_nonneg hD (Real.sqrt_nonneg _),
    fun η r hr => ?_⟩
  let Z := compactCovariantTensor (g r) (oneFormHeatEvolution g hb hg hflow η r)
  let T := compactCovariantTensor (g 0) η
  have henergy := (oneFormHeatEvolution_isSolution g hb hg hflow η).integral_normSq_le_exp_mul
    hgt
    (fun a ha x v w => (hflow a ⟨ha.1.le, ha.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds ha.1 ha.2))
    (C := C) (fun a ha x => by
      linarith [(abs_le.mp (hscalar a ⟨ha.1.le, ha.2.le⟩ x)).1])
    ⟨le_rfl, hb.le⟩ hr hr.1
  rw [oneFormHeatEvolution_initial] at henergy
  have hout := integral_normSq_compactTensorToCovariant (g r) 1 Z
  have hin := integral_normSq_compactTensorToCovariant (g 0) 1 T
  rw [compactTensorToCovariant_compactCovariantTensor] at hout hin
  have hsquare0 : ‖Z‖ ^ 2 ≤ Real.exp (C * r) * ‖T‖ ^ 2 := by
    rw [← hout, ← hin]
    simpa only [sub_zero] using henergy
  have hsquare : ‖Z‖ ^ 2 ≤ Real.exp (C * b) * ‖T‖ ^ 2 :=
    hsquare0.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hC)) (sq_nonneg ‖T‖))
  have hn : ‖Z‖ ≤ Real.sqrt (Real.exp (C * b)) * ‖T‖ := by
    simpa only [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg Z), abs_of_nonneg (norm_nonneg T)] using
      Real.sqrt_le_sqrt hsquare
  have hchange := (hmetric r hr).2 Z
  change ‖compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r)‖ ≤ D * ‖Z‖
    at hchange
  exact hchange.trans ((mul_le_mul_of_nonneg_left hn hD).trans_eq (by ring))

end RicciFlow.Analysis.Heat.Evolving
