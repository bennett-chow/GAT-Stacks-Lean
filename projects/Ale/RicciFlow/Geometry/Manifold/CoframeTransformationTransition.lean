/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFactorizationChart
import RicciFlow.Geometry.Manifold.CoframeAffine
import RicciFlow.Topology.GroupAction.TransformationChart

/-! # Actual open smooth transitions for transformation-group evaluation charts -/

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
/-- The evaluation charts of an actual coframe-affine transformation group
have open, smooth overlaps. Openness is obtained from actual coframe-family
uniqueness, rather than inferred merely from equality at one evaluation. -/
theorem evaluationChart_transition_open_smooth
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) =
        (omega y).toContinuousLinearMap)
    (G : Subgroup (M ≃ₜ M)) (hG : G ≤ Homeomorph.coframeAffineSubgroup omega)
    (Φ : R → G) (p₀ : M)
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p))
    (hΦpull : ∀ p t,
      (omega ((Φ t : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p) t) =
      (omega ((Φ t : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p₀) t))
    (e : PartialDiffeomorph 𝓘(ℝ, R) I R M ∞)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t) (g h : G) :
    let χ := Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he
    IsOpen ((χ g).symm.trans (χ h)).source ∧
      ContDiffOn ℝ ∞ ((χ g).symm.trans (χ h)) ((χ g).symm.trans (χ h)).source := by
  let χ := Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he
  let T := (χ g).symm.trans (χ h)
  let a : G := h⁻¹ * g
  let A : R → M → M := fun t p => ((a * Φ t : G) : M ≃ₜ M) p
  obtain ⟨ha, -, K, hK⟩ := hG a.property
  have hA (p : M) : ContMDiff 𝓘(ℝ, R) I ∞ (fun t => A t p) := ha.comp (hΦ p)
  have hApull (p : M) (t : R) :
      (omega (A t p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => A s p) t) =
      (omega (A t p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => A s p₀) t) := by
    have hd (q : M) : mfderiv 𝓘(ℝ, R) I (fun s => A s q) t =
        (mfderiv I I (a : M ≃ₜ M) ((Φ t : M ≃ₜ M) q)).comp
          (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) q) t) :=
      mfderiv_comp t (ha.mdifferentiableAt (by simp)) ((hΦ q).mdifferentiableAt (by simp))
    change (omega ((a : M ≃ₜ M) ((Φ t : M ≃ₜ M) p))).toContinuousLinearMap.comp _ =
      (omega ((a : M ≃ₜ M) ((Φ t : M ≃ₜ M) p₀))).toContinuousLinearMap.comp _
    rw [hd p, hd p₀, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hK, hK,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hΦpull p t]
  have hrepr (t : R) (ht : t ∈ T.source) :
      ∃ s ∈ e.source, Φ s = a * Φ t := by
    obtain ⟨s, hs, heq⟩ := ht.2
    refine ⟨s, hs, ?_⟩
    change h * Φ s = g * Φ t at heq
    have hv := congrArg (fun z : G => h⁻¹ * z) heq
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hv
  have hopen : IsOpen T.source := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨s, hs, heq⟩ := hrepr t ht
    obtain ⟨r, hr, -, m, hm, hmzero, hmmap, hmf⟩ :=
      exists_local_factorization_in_evaluation_chart c hcover theta htheta
        (fun y => (omega y).toContinuousLinearMap) hinverse hc
        (fun q p => (Φ q : M ≃ₜ M) p) p₀ hΦ hΦpull e he A isOpen_univ
        (fun p => (hA p).contMDiffOn) (fun p x _ => hApull p x)
        (mem_univ t) hs (fun p => congrArg (fun z : G => (z : M ≃ₜ M) p) heq)
    filter_upwards [ball_mem_nhds t hr, e.open_source.mem_nhds ht.1] with x hx hedom
    refine ⟨hedom, m x, hmmap hx, ?_⟩
    have hxgroup : Φ (m x) = a * Φ x := by
      apply Subtype.ext
      apply Homeomorph.ext
      intro p
      exact hmf x hx p
    change h * Φ (m x) = g * Φ x
    rw [hxgroup]
    change h * ((h⁻¹ * g) * Φ x) = g * Φ x
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have hmaps : MapsTo (fun t => A t p₀) T.source e.target := by
    intro t ht
    obtain ⟨s, hs, heq⟩ := hrepr t ht
    have hv : A t p₀ = e s :=
      (congrArg (fun z : G => (z : M ≃ₜ M) p₀) heq).symm.trans (he s hs)
    change A t p₀ ∈ e.target
    rw [hv]
    exact e.toPartialEquiv.map_source hs
  have hT : ContDiffOn ℝ ∞ T T.source := by
    have hd : ContDiffOn ℝ ∞ (fun t => e.symm (A t p₀)) T.source :=
      contMDiffOn_iff_contDiffOn.mp
        (e.symm.contMDiffOn.comp (hA p₀).contMDiffOn hmaps)
    apply hd.congr
    intro t ht
    change e.symm (((h⁻¹ * (g * Φ t) : G) : M ≃ₜ M) p₀) =
      e.symm ((((h⁻¹ * g) * Φ t : G) : M ≃ₜ M) p₀)
    rw [mul_assoc]
  exact ⟨hopen, hT⟩

end LocalCoframe
