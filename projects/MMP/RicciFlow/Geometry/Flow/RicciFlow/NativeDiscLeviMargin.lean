/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviInjection

/-! # Uniform Levi comparison on a finite refinement -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Positivity at each center gives a common quadratic
comparison on a finite refinement. Only local coefficient
regularity near the centers is used. -/
def nativeDiscLeviMarginContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (f : X → E → ℝ) (h : X → E → E →L[ℝ] E →L[ℝ] ℝ),
    (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
    (∀ p, ContinuousOn (h p) (U p) ∧ ContDiffOn ℝ 2 (f p) (U p) ∧
      ∀ v, v ≠ 0 → 0 < nativeDiscLevi (f p) (T p p) v) →
    ∃ (j : X → X) (V : X → Set E) (c : ℝ), (range j).Finite ∧ 0 < c ∧
      ∀ x, x ∈ (T (j x)).source ∧ IsOpen (V x) ∧ V x ⊆ U (j x) ∧ T (j x) x ∈ V x ∧
      ∀ z ∈ V x, ∀ v, c * h (j x) z v v ≤ nativeDiscLevi (f (j x)) z v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma disc_sphere_comparison (f : E → ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ) (z : E) (c : ℝ)
    (hs : ∀ w ∈ sphere (0 : E) 1, c * h w w < nativeDiscLevi f z w) (v : E) :
    c * h v v ≤ nativeDiscLevi f z v := by
  by_cases hv : v = 0
  · simp [hv, nativeDiscLevi]
  let a := ‖v‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hw : a • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have he : nativeDiscLevi f z (a • v) = a ^ 2 * nativeDiscLevi f z v := by
    unfold nativeDiscLevi
    rw [smul_comm Complex.I a v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hd := hs _ hw
  rw [he, show c * h (a • v) (a • v) = a ^ 2 * (c * h v v) by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring] at hd
  exact le_of_mul_le_mul_left hd.le (pow_pos ha 2)

private lemma disc_local_margin [FiniteDimensional ℂ E] (U : Set E) (x : E) (f : E → ℝ)
    (h : E → E →L[ℝ] E →L[ℝ] ℝ) (ho : IsOpen U) (hx : x ∈ U)
    (hh : ContinuousOn h U) (hf : ContDiffOn ℝ 2 f U)
    (hp : ∀ v, v ≠ 0 → 0 < nativeDiscLevi f x v) :
    ∃ (V : Set E) (r : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ c ∈ Ioc (0 : ℝ) r, ∀ z ∈ V, ∀ v, c * h z v v ≤ nativeDiscLevi f z v := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let A := {p : (E × ℝ) × E | p.1.2 * h p.1.1 p.2 p.2 < nativeDiscLevi f p.1.1 p.2}
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by decide)
  have hc := (hd.fderiv_of_isOpen (m := 0) ho (by decide)).continuousOn
  have hsub : {(x, (0 : ℝ))} ×ˢ sphere (0 : E) 1 ⊆ interior A := by
    rintro ⟨p, w⟩ ⟨(rfl : p = (x, (0 : ℝ))), hw⟩
    have ht : ContinuousAt (fun p : (E × ℝ) × E => p.1.1) ((x, (0 : ℝ)), w) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hv : ContinuousAt (fun p : (E × ℝ) × E => p.2) ((x, (0 : ℝ)), w) :=
      continuous_snd.continuousAt
    have hi := hv.const_smul Complex.I
    have hk := (hc.continuousAt (ho.mem_nhds hx)).comp ht
    have hg : ContinuousAt (fun p : (E × ℝ) × E => nativeDiscLevi f p.1.1 p.2)
        ((x, (0 : ℝ)), w) :=
      (((hk.clm_apply hv).clm_apply hv).add ((hk.clm_apply hi).clm_apply hi)).div_const 2
    have hl : ContinuousAt (fun p : (E × ℝ) × E => p.1.2 * h p.1.1 p.2 p.2)
        ((x, (0 : ℝ)), w) :=
      (continuous_snd.comp continuous_fst).continuousAt.mul
        ((((hh.continuousAt (ho.mem_nhds hx)).comp ht).clm_apply hv).clm_apply hv)
    apply mem_interior_iff_mem_nhds.mpr
    exact hl.eventually_lt hg (by simpa using hp w (Metric.ne_of_mem_sphere hw one_ne_zero))
  obtain ⟨V, W, hV, _, h₁, h₂, h₃⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hsub
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hV _ (h₁ (mem_singleton _))
  refine ⟨ball x r ∩ U, r / 2, isOpen_ball.inter ho, ⟨mem_ball_self hr, hx⟩,
    inter_subset_right, half_pos hr, ?_⟩
  intro c hcr z hz
  apply disc_sphere_comparison
  intro w hw
  have hm : (z, c) ∈ ball (x, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hz.1, by simpa [Real.dist_eq, abs_of_pos hcr.1] using
      hcr.2.trans_lt (half_lt_self hr)⟩
  change ((z, c), w) ∈ A
  exact interior_subset (h₃ (show ((z, c), w) ∈ V ×ˢ W from ⟨hs hm, h₂ hw⟩))

/-- Choose the comparison constant after the finite cover,
before the point in a selected patch or its tangent direction. -/
theorem native_disc_levi_margin : nativeDiscLeviMarginContract := by
  intro X E _ _ _ _ _ T U f h ht hg
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  choose W r hw hx hu hr he using fun p =>
    disc_local_margin (U p) (T p p) (f p) (h p) (ht p).2.1 (ht p).2.2.2
      (hg p).1 (hg p).2.1 (hg p).2.2
  obtain ⟨J, K, hk, hs⟩ := native_disc_cores T W fun p => ⟨(ht p).1, hw p, hx p⟩
  choose j hj hm using hs
  have hfin : (range j).Finite := J.finite_toSet.subset (range_subset_iff.mpr hj)
  obtain ⟨c, hc, hle⟩ := (hfin.image r).isCompact.exists_forall_le' continuousOn_id
    (a := (0 : ℝ)) (by rintro _ ⟨p, _, rfl⟩; exact hr p)
  refine ⟨j, W ∘ j, c, hfin, hc, fun x => ?_⟩
  exact ⟨(hm x).1, hw _, hu _, (hk _).2 (hm x).2,
    he _ c ⟨hc, hle _ (mem_image_of_mem r (mem_range_self x))⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
