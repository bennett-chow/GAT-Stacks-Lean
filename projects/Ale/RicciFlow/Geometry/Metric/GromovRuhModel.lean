/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.GromovRuhAllDimensions
import DifferentialGeometry.Topology.Manifold.ModelWithCorners

/-! # Gromov--Ruh for arbitrary finite-dimensional real models

The dimensional constants are chosen before the model, manifold and metric.
The identity model-change diffeomorphism transports the actual metric to a
Euclidean model. Returning the resulting presentation to the original model
retains the same nilpotent group, affine subgroup and translation index.
-/

noncomputable section
open Manifold LieGroup SemidirectProduct
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
universe uE v u

/-- The dimension-only Gromov--Ruh constants work for every real normed
model of that dimension. The resulting smooth presentation uses the original
manifold model and an ordinary simply connected nilpotent Lie group. -/
theorem exists_gromovRuh_constants_of_finrank (n : ℕ) :
    ∃ ε > 0, ∃ w : ℕ, 1 ≤ w ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
        ∀ (H : Type v) [TopologicalSpace H]
          (I : ModelWithCorners ℝ E H) [I.Boundaryless]
          (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          [T2Space M] [CompactSpace M] [ConnectedSpace M]
          (g : SmoothRiemannianMetric I M), g.AlmostFlatBound ε →
          ∃ N : SimplyConnectedNilpotentGroup.{0},
            Module.finrank ℝ N.Model = n ∧
              ∃ S : InfranilPresentation N.model N.Group I M,
                (translationKernel S.affineGroup).index ≤ w := by
  obtain ⟨ε, hε, w, hw, hclassify⟩ := exists_gromovRuh_constants_all_dimensions n
  refine ⟨ε, hε, w, hw, ?_⟩
  intro E instE instNorm instFin hdim H instH I instIB M instM instChart instMan
    instT2 instComp instConn g hflat
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Module.finBasisOfFinrankEq ℝ E hdim).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e
  let gJ := Diffeomorph.pullbackMetricCross g Φ.symm
  have hflatJ : gJ.AlmostFlatBound ε := hflat.pullback Φ.symm
  obtain ⟨N, hN, S, hindex⟩ := hclassify H J M gJ hflatJ
  let _ : ContinuousConstSMul S.affineGroup N.Group :=
    ContMDiffConstSMul.continuousConstSMul (I := N.model) ∞
  let S' : InfranilPresentation N.model N.Group I M :=
    { affineGroup := S.affineGroup
      diffeomorph := S.diffeomorph.trans Φ.symm }
  exact ⟨N, hN, S', hindex⟩

/-- For any finite-dimensional real model, a closed connected smooth
manifold is infranil exactly when it admits arbitrarily almost-flat metrics.
The chosen infranil presentation is independent of the metric tolerance. -/
theorem isInfranilManifold_iff_almostFlat_metrics_of_finiteDimensional
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    IsInfranilManifold.{0} I M ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : SmoothRiemannianMetric I M, g.AlmostFlatBound ε := by
  refine ⟨fun h => h.exists_almostFlat_metrics, ?_⟩
  intro h
  obtain ⟨ε, hε, _, _, hclassify⟩ :=
    exists_gromovRuh_constants_of_finrank (Module.finrank ℝ E)
  obtain ⟨g, hg⟩ := h ε hε
  obtain ⟨N, _, S, _⟩ := hclassify E rfl H I M g hg
  exact ⟨N, ⟨S⟩⟩

end DifferentialGeometry.SmoothRiemannianMetric
