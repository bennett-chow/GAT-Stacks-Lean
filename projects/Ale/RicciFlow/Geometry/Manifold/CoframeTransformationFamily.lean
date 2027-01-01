/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeTransformationTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth parameter families in the constructed coframe transformation atlas -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P R Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- An actual smooth family with initial-point-independent coframe pullback
is smooth into the constructed transformation atlas. The proof constructs
its local chart coordinates by uniqueness; group-valued continuity is not
assumed. -/
theorem contMDiffOn_transformation_family
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) =
        (omega y).toContinuousLinearMap)
    (G : Subgroup (M ≃ₜ M)) (hG : G ≤ Homeomorph.coframeAffineSubgroup omega)
    [TopologicalSpace G] [ChartedSpace R G] [IsManifold 𝓘(ℝ, R) ∞ G]
    (Φ : R → G) (p₀ : M)
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p))
    (hΦpull : ∀ p t,
      (omega ((Φ t : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p) t) =
      (omega ((Φ t : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p₀) t))
    (e : PartialDiffeomorph 𝓘(ℝ, R) I R M ∞)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
    (hzero : Φ 0 = 1) (hsource : 0 ∈ e.source)
    (hchart : ∀ g : G, (chartAt R g).toPartialEquiv =
      Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he g)
    (A : P → G) {U : Set P} (hU : IsOpen U)
    (hA : ∀ p, ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => (A x : M ≃ₜ M) p) U)
    (hApull : ∀ p x, x ∈ U →
      (omega ((A x : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun y => (A y : M ≃ₜ M) p) x) =
      (omega ((A x : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun y => (A y : M ≃ₜ M) p₀) x)) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, R) ∞ A U := by
  intro a ha
  let g : G := (A a)⁻¹
  let F : P → M → M := fun x p => ((g * A x : G) : M ≃ₜ M) p
  obtain ⟨hg, -, K, hK⟩ := hG g.property
  have hF (p : M) : ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => F x p) U :=
    hg.comp_contMDiffOn (hA p)
  have hFpull (p : M) (x : P) (hx : x ∈ U) :
      (omega (F x p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun y => F y p) x) =
      (omega (F x p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, P) I (fun y => F y p₀) x) := by
    have hd (q : M) : mfderiv 𝓘(ℝ, P) I (fun y => F y q) x =
        (mfderiv I I (g : M ≃ₜ M) ((A x : M ≃ₜ M) q)).comp
          (mfderiv 𝓘(ℝ, P) I (fun y => (A y : M ≃ₜ M) q) x) :=
      mfderiv_comp x (hg.mdifferentiableAt (by simp))
        (((hA q).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    change (omega ((g : M ≃ₜ M) ((A x : M ≃ₜ M) p))).toContinuousLinearMap.comp _ =
      (omega ((g : M ≃ₜ M) ((A x : M ≃ₜ M) p₀))).toContinuousLinearMap.comp _
    rw [hd p, hd p₀, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hK, hK,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hApull p x hx]
  have hbase (p : M) : (Φ 0 : M ≃ₜ M) p = F a p := by
    change (Φ 0 : M ≃ₜ M) p = (((A a)⁻¹ * A a : G) : M ≃ₜ M) p
    rw [hzero, inv_mul_cancel]
  obtain ⟨r, hr, -, m, hm, -, hmmap, hmf⟩ :=
    exists_local_factorization_in_evaluation_chart c hcover theta htheta
      (fun y => (omega y).toContinuousLinearMap) hinverse hc
      (fun t p => (Φ t : M ≃ₜ M) p) p₀ hΦ hΦpull e he F hU hF hFpull ha hsource hbase
  have hmap : MapsTo m (ball a r) (chartAt R (A a)).target := by
    rw [hchart]
    exact hmmap
  have hsm : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, R) ∞
      (fun x => (chartAt R (A a)).symm (m x)) (ball a r) :=
    contMDiffOn_chart_symm.comp hm.contMDiffOn hmap
  have heq : A =ᶠ[𝓝 a] (fun x => (chartAt R (A a)).symm (m x)) := by
    filter_upwards [ball_mem_nhds a hr] with x hx
    have hgroup : Φ (m x) = (A a)⁻¹ * A x := by
      apply Subtype.ext
      exact Homeomorph.ext (hmf x hx)
    change A x = (chartAt R (A a)).toPartialEquiv.symm (m x)
    rw [hchart]
    change A x = A a * Φ (m x)
    rw [hgroup, ← mul_assoc, mul_inv_cancel, one_mul]
  exact ((hsm.contMDiffAt (ball_mem_nhds a hr)).congr_of_eventuallyEq heq).contMDiffWithinAt

end LocalCoframe
