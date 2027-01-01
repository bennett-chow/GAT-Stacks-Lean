/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TransformationEvaluation

/-! # Local invertibility of the actual orbit evaluation -/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace Homeomorph
variable {R F H M : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]
  (G : Subgroup (M ≃ₜ M)) [TopologicalSpace G] [ChartedSpace R G]
  [IsManifold 𝓘(ℝ, R) ∞ G]
  (Φ : R → G) (p₀ : M) (e : PartialDiffeomorph 𝓘(ℝ, R) I R M ∞)
  (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
  (hchart : ∀ g : G, (chartAt R g).toPartialEquiv =
    evaluationChart G Φ p₀ e.toPartialEquiv he g)

include hchart

/-- The actual orbit evaluation is a local diffeomorphism everywhere in
its evaluation-chart topology. The reference evaluation chart and smooth
inverses of the actual transformations supply both inverse branches. -/
theorem isLocalDiffeomorph_evaluation_of_evaluationCharts
    (hG : ∀ g : G, ContMDiff I I ∞ (g : M ≃ₜ M))
    (hGinv : ∀ g : G, ContMDiff I I ∞ ((g⁻¹ : G) : M ≃ₜ M)) :
    IsLocalDiffeomorph 𝓘(ℝ, R) I ∞ (fun g : G => (g : M ≃ₜ M) p₀) := by
  intro g
  let d : PartialDiffeomorph 𝓘(ℝ, R) 𝓘(ℝ, R) G R ∞ := {
    toPartialEquiv := (chartAt R g).toPartialEquiv
    open_source := (chartAt R g).open_source
    open_target := (chartAt R g).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hd : g ∈ d.source := mem_chart_source R g
  have hinv (t : R) : d.symm t = g * Φ t :=
    congrArg (fun a : PartialEquiv G R => a.symm t) (hchart g)
  have ht : d g ∈ e.source := by
    have h := d.toPartialEquiv.map_source hd
    change d g ∈ (chartAt R g).toPartialEquiv.target at h
    rw [hchart] at h
    exact h
  let a : Diffeomorph I I M M ∞ := {
    toEquiv := (g : M ≃ₜ M).toEquiv
    contMDiff_toFun := hG g
    contMDiff_invFun := hGinv g }
  have hcoord : IsLocalDiffeomorphAt 𝓘(ℝ, R) I ∞
      (fun t => (g : M ≃ₜ M) (e t)) (d g) :=
    (e.isLocalDiffeomorphAt _ _ ∞ ht).comp (K := I) (P := M) (a.isLocalDiffeomorph _)
  have heq : ((fun h : G => (h : M ≃ₜ M) p₀) ∘ d.symm) =ᶠ[𝓝 (d g)]
      (fun t => (g : M ≃ₜ M) (e t)) := by
    filter_upwards [e.open_source.mem_nhds ht] with t ht
    change (d.symm t : M ≃ₜ M) p₀ = _
    rw [hinv]
    change (g : M ≃ₜ M) ((Φ t : M ≃ₜ M) p₀) = _
    rw [he t ht]
  have hcomp := DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq heq hcoord
  have h := DifferentialGeometry.isLocalDiffeomorphAt_of_comp hcomp
    (d.symm.isLocalDiffeomorphAt _ _ ∞ (d.toPartialEquiv.map_source hd))
  change IsLocalDiffeomorphAt 𝓘(ℝ, R) I ∞ (fun h : G => (h : M ≃ₜ M) p₀)
    (d.toPartialEquiv.symm (d g)) at h
  rwa [d.toPartialEquiv.left_inv hd] at h

end Homeomorph
