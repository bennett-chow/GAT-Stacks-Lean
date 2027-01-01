/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.GroupAction.TransformationChart
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth evaluation in actual transformation charts -/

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

/-- Evaluation is genuinely smooth for the topology of evaluation charts,
provided the actual transformations and parameter evaluations are smooth.
No continuity inherited from the ambient homeomorphism space is used. -/
theorem contMDiff_evaluation_of_evaluationCharts
    (hG : ∀ g : G, ContMDiff I I ∞ (g : M ≃ₜ M))
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p))
    (p : M) : ContMDiff 𝓘(ℝ, R) I ∞ (fun g : G => (g : M ≃ₜ M) p) := by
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
  have hcomp : ContMDiff 𝓘(ℝ, R) I ∞
      ((fun g : G => (g : M ≃ₜ M) p) ∘ d.symm) := by
    have hfun : ((fun g : G => (g : M ≃ₜ M) p) ∘ d.symm) =
        (fun t => (g : M ≃ₜ M) ((Φ t : M ≃ₜ M) p)) := by
      funext t
      rw [Function.comp_apply, hinv]
      rfl
    rw [hfun]
    exact (hG g).comp (hΦ p)
  have h := (d.symm.isLocalDiffeomorphAt 𝓘(ℝ, R) 𝓘(ℝ, R) ∞
    (d.toPartialEquiv.map_source hd)).contMDiffAt_of_comp (hcomp (d g))
  change ContMDiffAt 𝓘(ℝ, R) I ∞ (fun g : G => (g : M ≃ₜ M) p)
    (d.toPartialEquiv.symm (d.toPartialEquiv g)) at h
  rwa [d.toPartialEquiv.left_inv hd] at h

/-- The constructed transformation topology is Hausdorff: distinct actual
homeomorphisms are separated by a smooth, hence continuous, evaluation. -/
theorem t2Space_of_evaluationCharts [T2Space M]
    (hG : ∀ g : G, ContMDiff I I ∞ (g : M ≃ₜ M))
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p)) :
    T2Space G := by
  apply T2Space.of_injective_continuous
    (f := fun g : G => fun p : M => (g : M ≃ₜ M) p)
  · intro g h heq
    apply Subtype.ext
    exact Homeomorph.ext (congrFun heq)
  · exact continuous_pi (fun p =>
      (contMDiff_evaluation_of_evaluationCharts G Φ p₀ e he hchart hG hΦ p).continuous)

end Homeomorph
