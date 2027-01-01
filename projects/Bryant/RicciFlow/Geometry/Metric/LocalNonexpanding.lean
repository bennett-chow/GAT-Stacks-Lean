/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import DifferentialGeometry.Topology.LocalLipschitzVariation

/-! # A local contraction into a metric space contracts Riemannian distance -/
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
namespace RicciFlow.Metric

/-- Local nonexpansion in intrinsic distance bounds the variation of each smooth
curve and hence gives global nonexpansion, even on an incomplete manifold. -/
theorem edist_le_riemannianEDistOf_of_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
    {Y : Type*} [PseudoEMetricSpace Y] (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (F : M → Y)
    (hloc : ∀ x, ∃ W ∈ 𝓝 x, ∀ u ∈ W, ∀ v ∈ W, edist (F u) (F v) ≤ riemannianEDistOf G u v)
    (x y : M) : edist (F x) (F y) ≤ riemannianEDistOf G x y := by
  let I := 𝓘(ℝ, E)
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I _
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨γ,hx,hy,hγ,hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  have hvar := DifferentialGeometry.Topology.eVariationOn_comp_le_of_locally_lipschitzOn
    (f := F) (C := 1) hγ.continuousOn (fun z _ => by
      obtain ⟨W,hW,h⟩ := hloc z
      refine ⟨W,hW,fun u hu v hv => ?_⟩
      change edist (F u) (F v) ≤ (1 : ℝ≥0∞) * riemannianEDistOf G u v
      simpa only [one_mul] using h u hu v hv)
  have hAB := eVariationOn.edist_le (F ∘ γ) (s := Icc (0 : ℝ) 1)
    (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [Function.comp_apply,Function.comp_apply,hx,hy] at hAB
  rw [ENNReal.coe_one,one_mul] at hvar
  exact hAB.trans (hvar.trans ((riemannianCurveVariation_le_pathELength G hγ).trans hL.le))

end RicciFlow.Metric
