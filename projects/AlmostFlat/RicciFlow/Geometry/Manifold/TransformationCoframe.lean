/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TransformationEvaluation
import RicciFlow.Geometry.Manifold.CoframeTransformationProduct

/-! # Initial-point independence of the actual evaluation differential -/

noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {R E F H M : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual coframe pullback along orbit evaluation is independent of
its initial point. The local parameter identity extends through the true
evaluation atlas and genuine affine transformations. -/
theorem coframe_evaluation_mfderiv_eq
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (G : Subgroup (M ≃ₜ M)) (hG : G ≤ Homeomorph.coframeAffineSubgroup omega)
    [TopologicalSpace G] [ChartedSpace R G] [IsManifold 𝓘(ℝ, R) ∞ G]
    (Φ : R → G) (p₀ : M)
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p))
    (hΦpull : ∀ p t,
      (omega ((Φ t : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p) t) =
      (omega ((Φ t : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p₀) t))
    (e : PartialEquiv R M)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
    (hchart : ∀ g : G, (chartAt R g).toPartialEquiv =
      Homeomorph.evaluationChart G Φ p₀ e he g) (g : G) (p : M) :
    (omega ((g : M ≃ₜ M) p)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) p) g) =
    (omega ((g : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) p₀) g) := by
  let d : PartialDiffeomorph 𝓘(ℝ, R) 𝓘(ℝ, R) G R ∞ := {
    toPartialEquiv := (chartAt R g).toPartialEquiv
    open_source := (chartAt R g).open_source
    open_target := (chartAt R g).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hd : g ∈ d.source := mem_chart_source R g
  have ht : d g ∈ d.target := d.toPartialEquiv.map_source hd
  have hinv (t : R) : d.symm t = g * Φ t :=
    congrArg (fun a : PartialEquiv G R => a.symm t) (hchart g)
  have hleft : d.symm (d g) = g := d.toPartialEquiv.left_inv hd
  have hparam :
      (omega ((d.symm (d g) : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun t => (d.symm t : M ≃ₜ M) p) (d g)) =
      (omega ((d.symm (d g) : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun t => (d.symm t : M ≃ₜ M) p₀) (d g)) := by
    have hfun (q : M) : (fun t => (d.symm t : M ≃ₜ M) q) =
        (fun t => (g : M ≃ₜ M) ((Φ t : M ≃ₜ M) q)) := by
      funext t
      rw [hinv]
      rfl
    rw [hfun p, hfun p₀, congrFun (hfun p) (d g), congrFun (hfun p₀) (d g)]
    exact coframe_pullback_left_comp omega (g : M ≃ₜ M) (hG g.property)
      (fun t p => (Φ t : M ≃ₜ M) p) p₀ hΦ hΦpull p (d g)
  have hlocal := d.symm.isLocalDiffeomorphAt _ _ ∞ ht
  have heval (q : M) : ContMDiff 𝓘(ℝ, R) I ∞ (fun h : G => (h : M ≃ₜ M) q) :=
    Homeomorph.contMDiff_evaluation_of_evaluationCharts G Φ p₀ e he hchart
      (fun h => (hG h.property).1) hΦ q
  have hchain (q : M) :
      mfderiv 𝓘(ℝ, R) I (fun t => (d.symm t : M ≃ₜ M) q) (d g) =
      (mfderiv 𝓘(ℝ, R) I (fun h : G => (h : M ≃ₜ M) q) g).comp
        (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) d.symm (d g)) := by
    have h := mfderiv_comp (d g) ((heval q).mdifferentiableAt (by simp))
      (hlocal.mdifferentiableAt (by simp))
    rw [hleft] at h
    exact h
  rw [hleft, hchain p, hchain p₀, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc] at hparam
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, hv⟩ := (hlocal.mfderivToContinuousLinearEquiv (by simp)).surjective w
  exact hv ▸ congrArg (fun A : R →L[ℝ] E => A v) hparam

end LocalCoframe
