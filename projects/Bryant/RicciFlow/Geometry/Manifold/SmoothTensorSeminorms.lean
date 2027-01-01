/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ContinuousMapCompactSeminorms
import RicciFlow.Geometry.Manifold.SmoothTensorTopology

/-!
# Compact component derivative seminorms on smooth two-tensors

These are the uniform norms of the actual component jets in an arbitrary smooth
chart and local tensor frame. They generate the already installed tensor topology.
-/

noncomputable section
open TopologicalSpace Set Topology
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The uniform norm of a genuine component derivative on a compact chart restriction. -/
def chartSeminorm (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (K : Compacts c.chart.val.target) :
    Seminorm ℝ (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :=
  (ContinuousMap.compactSeminorm K).comp (componentJet c i j)

/-- The seminorm evaluates to the actual compact restriction norm. -/
theorem chartSeminorm_apply (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (K : Compacts c.chart.val.target)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    chartSeminorm c i j K A =
      ‖(componentJet c i j A).restrict (K : Set c.chart.val.target)‖ := rfl

/-- The family of every compact component derivative seminorm. -/
def seminormFamily :
    SeminormFamily ℝ (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
      ((c : ChartFrame E M) ×
        (_ : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) ×
          (_ : ℕ) × Compacts c.chart.val.target) :=
  fun a => chartSeminorm a.1 a.2.1 a.2.2.1 a.2.2.2

/-- These compact derivative seminorms generate the existing component-jet topology. -/
theorem withSeminorms : WithSeminorms (seminormFamily (E := E) (M := M)) := by
  have hj (c : ChartFrame E M)
      (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ) :
      WithSeminorms (topology := TopologicalSpace.induced (componentJet c i j) inferInstance)
        (fun K : Compacts c.chart.val.target => chartSeminorm c i j K) :=
    LinearMap.withSeminorms_induced ContinuousMap.withSeminorms_compact (componentJet c i j)
  have hi (c : ChartFrame E M)
      (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) :
      WithSeminorms
        (topology := ⨅ j : ℕ, TopologicalSpace.induced (componentJet c i j) inferInstance)
        (SeminormFamily.sigma fun j =>
          fun K : Compacts c.chart.val.target => chartSeminorm c i j K) :=
    withSeminorms_iInf (hj c i)
  have hc (c : ChartFrame E M) :
      WithSeminorms
        (topology := ⨅ i, ⨅ j, TopologicalSpace.induced (componentJet c i j) inferInstance)
        (SeminormFamily.sigma fun i => SeminormFamily.sigma fun j =>
          fun K : Compacts c.chart.val.target => chartSeminorm c i j K) :=
    withSeminorms_iInf (hi c)
  exact withSeminorms_iInf
    (ι := ChartFrame E M)
    (p := fun c => SeminormFamily.sigma fun i => SeminormFamily.sigma fun j =>
      fun K : Compacts c.chart.val.target => chartSeminorm c i j K)
    (t := fun c => ⨅ i, ⨅ j, TopologicalSpace.induced (componentJet c i j) inferInstance) hc

/-- Each compact component derivative seminorm is continuous. -/
theorem continuous_chartSeminorm (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (K : Compacts c.chart.val.target) : Continuous (chartSeminorm c i j K) :=
  withSeminorms.continuous_seminorm ⟨c, i, j, K⟩

/-- Evaluation at any point of the compact set is controlled by the seminorm. -/
theorem norm_componentJet_le_chartSeminorm (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (K : Compacts c.chart.val.target)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (x : c.chart.val.target) (hx : x ∈ K) :
    ‖componentJet c i j A x‖ ≤ chartSeminorm c i j K A := by
  rw [chartSeminorm_apply]
  exact ContinuousMap.norm_coe_le_norm
    ((componentJet c i j A).restrict (K : Set c.chart.val.target)) ⟨x, hx⟩

/-- On an empty compact set the component derivative seminorm is zero. -/
theorem chartSeminorm_bot (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    chartSeminorm c i j ⊥ A = 0 := by
  rw [chartSeminorm_apply]
  have : (componentJet c i j A).restrict (↑(⊥ : Compacts c.chart.val.target)) = 0 := by
    ext x
    exact False.elim x.prop
  rw [this, norm_zero]

/-- The order-zero seminorm is exactly the compact norm of the actual component function. -/
theorem chartSeminorm_zero (c : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)))
    (K : Compacts c.chart.val.target)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    chartSeminorm c i 0 K A =
      ‖(⟨fun x => component c i A (c.chart.val.symm x),
        (contDiffOn_component c i A).continuousOn.domRestrict⟩ : C(c.chart.val.target, ℝ)).restrict
          (K : Set c.chart.val.target)‖ := by
  let f : C(c.chart.val.target, ℝ) :=
    ⟨fun x => component c i A (c.chart.val.symm x),
      (contDiffOn_component c i A).continuousOn.domRestrict⟩
  rw [chartSeminorm_apply]
  change ‖(componentJet c i 0 A).restrict (K : Set c.chart.val.target)‖ =
    ‖f.restrict (K : Set c.chart.val.target)‖
  have hnorm (x : K) :
      ‖(componentJet c i 0 A).restrict (K : Set c.chart.val.target) x‖ =
        ‖f.restrict (K : Set c.chart.val.target) x‖ := by
    change ‖iteratedFDerivWithin ℝ 0 (component c i A ∘ c.chart.val.symm)
      c.chart.val.target x.val.val‖ = ‖component c i A (c.chart.val.symm x.val.val)‖
    exact norm_iteratedFDerivWithin_zero
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact (hnorm x).trans_le (ContinuousMap.norm_coe_le_norm _ x)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact (hnorm x).symm.trans_le (ContinuousMap.norm_coe_le_norm _ x)

end SmoothTensorTopology
