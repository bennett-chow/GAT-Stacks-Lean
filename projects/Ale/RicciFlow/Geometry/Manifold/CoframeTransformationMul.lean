/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeTransformationFamily
import RicciFlow.Geometry.Manifold.CoframeTransformationProduct
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Smooth multiplication in the actual coframe transformation atlas -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {R Q E F H M ι : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication in the actual transformation group is smooth for the
constructed evaluation atlas. The proof differentiates genuine two-parameter
compositions and uses coframe uniqueness to produce group coordinates. -/
theorem contMDiffMul_of_coframe_evaluationCharts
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
    (hΦjoint : ContMDiff (𝓘(ℝ, R).prod I) I ∞
      (fun q : R × M => (Φ q.1 : M ≃ₜ M) q.2))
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
    : ContMDiffMul 𝓘(ℝ, R) ∞ G := by
  have hΦ (p : M) : ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p) :=
    hΦjoint.comp (contMDiff_id.prodMk contMDiff_const)
  have hfamily (g h : G) : ContMDiff 𝓘(ℝ, R × R) 𝓘(ℝ, R) ∞
      (fun q : R × R => (g * Φ q.1) * (h * Φ q.2)) := by
    let A : R → M ≃ₜ M := fun t => (g * Φ t : G)
    let B : R → M ≃ₜ M := fun t => (h * Φ t : G)
    have hA : ContMDiff (𝓘(ℝ, R).prod I) I ∞ (fun q : R × M => A q.1 q.2) :=
      (hG g.property).1.comp hΦjoint
    have hB (p : M) : ContMDiff 𝓘(ℝ, R) I ∞ (fun t => B t p) :=
      (hG h.property).1.comp (hΦ p)
    have hApull := coframe_pullback_left_comp omega (g : M ≃ₜ M) (hG g.property)
      (fun t p => (Φ t : M ≃ₜ M) p) p₀ hΦ hΦpull
    have hBpull := coframe_pullback_left_comp omega (h : M ≃ₜ M) (hG h.property)
      (fun t p => (Φ t : M ≃ₜ M) p) p₀ hΦ hΦpull
    apply contMDiffOn_univ.mp
    apply contMDiffOn_transformation_family c hcover theta htheta omega hinverse hc
      G hG Φ p₀ hΦ hΦpull e he hzero hsource hchart
      (fun q : R × R => (g * Φ q.1) * (h * Φ q.2)) isOpen_univ
    · intro p
      exact (hA.comp (contDiff_fst.contMDiff.prodMk
        ((hB p).comp contDiff_snd.contMDiff))).contMDiffOn
    · intro p q _
      exact coframe_pullback_family_mul omega A B p₀
        (fun t => hG (g * Φ t).property) hA hB hApull hBpull p q
  let d (g : G) : PartialDiffeomorph 𝓘(ℝ, R) 𝓘(ℝ, R) G R ∞ := {
    toPartialEquiv := (chartAt R g).toPartialEquiv
    open_source := (chartAt R g).open_source
    open_target := (chartAt R g).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hd (g : G) : g ∈ (d g).source := mem_chart_source R g
  have hinv (g : G) (t : R) : (d g).symm t = g * Φ t :=
    congrArg (fun a : PartialEquiv G R => a.symm t) (hchart g)
  refine ⟨?_⟩
  rintro ⟨g, h⟩
  let D := DifferentialGeometry.Topology.PartialDiffeomorph.prod (d g).symm (d h).symm
  let t : R × R := (d g g, d h h)
  have ht : t ∈ D.source :=
    ⟨(d g).toPartialEquiv.map_source (hd g), (d h).toPartialEquiv.map_source (hd h)⟩
  have heq : (fun q : R × R => (D q).1 * (D q).2) =
      (fun q : R × R => (g * Φ q.1) * (h * Φ q.2)) := by
    funext q
    change (d g).symm q.1 * (d h).symm q.2 = _
    rw [hinv, hinv]
  have hcomp : ContMDiff (𝓘(ℝ, R).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) ∞
      ((fun q : G × G => q.1 * q.2) ∘ D) := by
    change ContMDiff (𝓘(ℝ, R).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) ∞
      (fun q : R × R => (D q).1 * (D q).2)
    rw [heq]
    have hf := hfamily g h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf
    exact hf
  have hresult := (D.isLocalDiffeomorphAt _ _ ∞ ht).contMDiffAt_of_comp (hcomp t)
  have hleft : D t = (g, h) := by
    change ((d g).toPartialEquiv.symm (d g g), (d h).toPartialEquiv.symm (d h h)) = (g, h)
    rw [(d g).toPartialEquiv.left_inv (hd g), (d h).toPartialEquiv.left_inv (hd h)]
  rwa [hleft] at hresult

end LocalCoframe
