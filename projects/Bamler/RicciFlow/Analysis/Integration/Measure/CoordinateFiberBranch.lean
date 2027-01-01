/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CoordinateInverseIntegration
import Mathlib.Algebra.BigOperators.Finprod

/-! # Weighted full fibers supported in one actual inverse branch

A weight whose ordinary support lies in an actual coordinate inverse target
has at most one nonzero contribution in each full fiber. Local branch integration
then gives the literal full-fiber/full-preimage identity, with its Gram factor.
This is the one-branch localization for the corrected weighted area formula in
Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, after `eq_nab_w_bound`
and in `Cl_m_12`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  MeasureTheory Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the actual full-fiber sum of a signed continuous weight supported
in one actual inverse target gives its Jacobian-weighted full-preimage integral. -/
theorem integral_finsum_coordinate_fiber_eq_of_support_subset_inverse_target
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p)
    (w : M → ℝ) (hw : Continuous w) (hsupp : Function.support w ⊆ h.localInverse.target)
    {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hB : MeasurableSet B) :
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, w q) ∂volume) =
      ∫ q in Y ⁻¹' B, w q * Real.sqrt (G q).det
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let F := fun z => ∑ᶠ q : Y ⁻¹' {z}, w q
  have hmap {q : M} (hq : q ∈ h.localInverse.target) : Y q ∈ h.localInverse.source := by
    have hq' : q ∈ h.choose.source := hq
    have heq : Y q = h.choose q := h.choose_spec.2 hq'
    change Y q ∈ h.choose.target
    rw [heq]
    exact h.choose.map_source hq'
  have hsingle {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
      (hz : z ∈ h.localInverse.source) : F z = w (h.localInverse z) := by
    let q₀ : Y ⁻¹' {z} := ⟨h.localInverse z, h.localInverse_right_inv hz⟩
    change (∑ᶠ q : Y ⁻¹' {z}, w q) = w q₀
    apply finsum_eq_single
    intro q hq
    by_contra hn
    apply hq
    apply Subtype.ext
    have hleft := h.localInverse_left_inv (hsupp hn)
    have hqz : Y q = z := q.property
    change h.localInverse (Y q) = q at hleft
    rw [hqz] at hleft
    exact hleft.symm
  have hzero {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
      (hz : z ∉ h.localInverse.source) : F z = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    by_contra hn
    apply hz
    have hqz : Y q = z := q.property
    simpa only [hqz] using hmap (hsupp hn)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  have hY : Continuous Y :=
    L.symm.continuous.comp (continuous_pi (fun i => (hy i).continuous))
  let K := B ∩ h.localInverse.source
  have hK : MeasurableSet K := hB.inter h.localInverse.open_source.measurableSet
  have himage : h.localInverse '' K = h.localInverse.target ∩ Y ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨z, ⟨hzB, hzs⟩, rfl⟩
      refine ⟨h.localInverse.toPartialEquiv.map_source hzs, ?_⟩
      change Y (h.localInverse z) ∈ B
      rw [show Y (h.localInverse z) = z from h.localInverse_right_inv hzs]
      exact hzB
    · rintro ⟨hqt, hqB⟩
      exact ⟨Y q, ⟨hqB, hmap hqt⟩, h.localInverse_left_inv hqt⟩
  have hbranch : (∫ q in h.localInverse '' K, w q * Real.sqrt (G q).det
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ z in K, w (h.localInverse z) ∂volume :=
    integral_coordinateLocalInverse_image_mul_sqrt_gram_det g y hy h hK
      inter_subset_right w hw
  have hfiber : (∫ z in B, F z ∂volume) = ∫ z in K, F z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB inter_subset_left
    intro z hz
    exact hzero (fun hzs => hz.2 ⟨hz.1, hzs⟩)
  have hdomain : (∫ q in Y ⁻¹' B, w q * Real.sqrt (G q).det
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ q in h.localInverse.target ∩ Y ⁻¹' B, w q * Real.sqrt (G q).det
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hB.preimage hY.measurable) inter_subset_right
    intro q hq
    have hwq : w q = 0 := by
      by_contra hn
      exact hq.2 ⟨hsupp hn, hq.1⟩
    rw [hwq, zero_mul]
  change (∫ z in B, F z ∂volume) = _
  rw [hfiber, hdomain, ← himage, hbranch]
  apply setIntegral_congr_fun hK
  intro z hz
  exact hsingle hz.2

end DifferentialGeometry.Integral.Measure
