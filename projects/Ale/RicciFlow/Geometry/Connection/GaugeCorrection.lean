/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A small endomorphism produces an actual smooth gauge

Smallness is measured in the specified Riemannian metric, not the chart norm.
Pointwise injectivity and finite dimensionality supply the inverse; smoothness
of the inverse field then follows from the bundle inverse theorem.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth endomorphism with relative metric norm strictly below one gives
an actual smooth invertible gauge `id + σ`, with a smooth inverse and the
explicit relative bound on that inverse. The smallness threshold may vary
from point to point. -/
theorem SmoothRiemannianMetric.exists_gauge_id_add
    (g : SmoothRiemannianMetric I M)
    (σ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (r : M → ℝ) (hr : ∀ x, r x < 1)
    (hsmall : ∀ x v, Real.sqrt (g.inner x (σ x v) (σ x v)) ≤
      r x * Real.sqrt (g.inner x v v)) :
    ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      (∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + σ x) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).symm.toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) ∧
      ∀ x v, Real.sqrt (g.inner x ((φ x).symm v) ((φ x).symm v)) ≤
        (1 - r x)⁻¹ * Real.sqrt (g.inner x v v) := by
  let f (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
    ContinuousLinearMap.id ℝ _ + σ x
  have hlower (x : M) (v : TangentSpace I x) :
      (1 - r x) * Real.sqrt (g.inner x v v) ≤ Real.sqrt (g.inner x (f x v) (f x v)) := by
    have ht := Geometry.Riemannian.sqrt_inner_add_le g x (f x v) (-(σ x v))
    have he : f x v + -(σ x v) = v := by simp [f]
    rw [he] at ht
    simp only [map_neg, neg_apply, neg_neg] at ht
    linarith [hsmall x v]
  have hbij (x : M) : Function.Bijective (f x) := by
    have hinj : Function.Injective (f x) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change f x v = 0 at hv
      have hvn := hlower x v
      rw [hv] at hvn
      simp only [map_zero, Real.sqrt_zero] at hvn
      have hs : Real.sqrt (g.inner x v v) = 0 := by
        nlinarith [Real.sqrt_nonneg (g.inner x v v), hr x]
      by_contra hv0
      have hp := Real.sqrt_pos.mpr (g.pos x v hv0)
      linarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (f x).toLinearMap)).mp hinj⟩
  let φ (x : M) := (LinearEquiv.ofBijective (f x).toLinearMap (hbij x)).toContinuousLinearEquiv
  have heq (x : M) : (φ x).toContinuousLinearMap = f x := by ext; rfl
  have hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    simp only [heq]
    exact ContMDiff.add_section contMDiff_id.clm_bundle_id hσ
  refine ⟨φ, heq, hf, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.inverse_equiv] using
      hf.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  · intro x v
    have h := hlower x ((φ x).symm v)
    have he : f x ((φ x).symm v) = v := by
      rw [← heq]
      exact (φ x).apply_symm_apply v
    rw [he] at h
    calc
      Real.sqrt (g.inner x ((φ x).symm v) ((φ x).symm v)) ≤
          Real.sqrt (g.inner x v v) / (1 - r x) :=
        (le_div_iff₀ (sub_pos.mpr (hr x))).mpr (by simpa only [mul_comm] using h)
      _ = _ := by rw [div_eq_mul_inv, mul_comm]

end DifferentialGeometry
