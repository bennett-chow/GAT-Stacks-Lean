/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TransformationEvaluation
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! # Joint smoothness of the actual transformation action -/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace Homeomorph
variable {R F H M : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]
  (G : Subgroup (M ≃ₜ M)) [TopologicalSpace G] [ChartedSpace R G]
  [IsManifold 𝓘(ℝ, R) ∞ G]
  (Φ : R → G) (p₀ : M) (e : PartialEquiv R M)
  (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
  (hchart : ∀ g : G, (chartAt R g).toPartialEquiv = evaluationChart G Φ p₀ e he g)

include hchart

/-- Actual evaluation is jointly smooth in the transformation and source
point for the evaluation-chart topology. -/
theorem contMDiff_action_of_evaluationCharts
    (hG : ∀ g : G, ContMDiff I I ∞ (g : M ≃ₜ M))
    (hΦ : ContMDiff (𝓘(ℝ, R).prod I) I ∞
      (fun q : R × M => (Φ q.1 : M ≃ₜ M) q.2)) :
    ContMDiff (𝓘(ℝ, R).prod I) I ∞ (fun q : G × M => (q.1 : M ≃ₜ M) q.2) := by
  rintro ⟨g, p⟩
  let d : PartialDiffeomorph 𝓘(ℝ, R) 𝓘(ℝ, R) G R ∞ := {
    toPartialEquiv := (chartAt R g).toPartialEquiv
    open_source := (chartAt R g).open_source
    open_target := (chartAt R g).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hd : g ∈ d.source := mem_chart_source R g
  have hinv (t : R) : d.symm t = g * Φ t :=
    congrArg (fun a : PartialEquiv G R => a.symm t) (hchart g)
  let D := DifferentialGeometry.Topology.PartialDiffeomorph.prod d.symm
    (Diffeomorph.refl I M ∞).toPartialDiffeomorph
  let t : R × M := (d g, p)
  have ht : t ∈ D.source := ⟨d.toPartialEquiv.map_source hd, mem_univ p⟩
  have hcomp : ContMDiff (𝓘(ℝ, R).prod I) I ∞
      ((fun q : G × M => (q.1 : M ≃ₜ M) q.2) ∘ D) := by
    have heq : ((fun q : G × M => (q.1 : M ≃ₜ M) q.2) ∘ D) =
        (fun q : R × M => (g : M ≃ₜ M) ((Φ q.1 : M ≃ₜ M) q.2)) := by
      funext q
      change (d.symm q.1 : M ≃ₜ M) q.2 = _
      rw [hinv]
      rfl
    rw [heq]
    exact (hG g).comp hΦ
  have h := (D.isLocalDiffeomorphAt _ _ ∞ ht).contMDiffAt_of_comp (hcomp t)
  have hleft : D t = (g, p) := by
    change (d.toPartialEquiv.symm (d g), p) = (g, p)
    rw [d.toPartialEquiv.left_inv hd]
  rwa [hleft] at h

end Homeomorph
