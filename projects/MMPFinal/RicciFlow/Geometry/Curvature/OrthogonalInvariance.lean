/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import RicciFlow.Analysis.InnerProductSpace.OrthogonalInvariantBilinear

/-! # Actual Ricci isotropy from the standard orthogonal action

The action is by the actual linear orthogonal maps of the model vector space,
with their actual manifold derivatives. A possibly trivial abstract group action
is not a substitute. Metric invariance holds at every point, as required for
Ricci naturality; the resulting isotropy is asserted only at the common fixed
point zero. No identification of the metric there with the ambient inner
product is assumed.
-/

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual ambient orthogonal symmetry of a smooth metric preserves its
actual Ricci tensor. -/
theorem ricciTensor_linearIsometryEquiv
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (A : E ≃ₗᵢ[ℝ] E)
    (hA : ∀ x v w : E, g.inner (A x) (A v) (A w) = g.inner x v w)
    (x v w : E) : ricciTensor g (A x) (A v) (A w) = ricciTensor g x v w := by
  let D := A.toContinuousLinearEquiv.toDiffeomorph
  have hD := D.isLocalDiffeomorph
  have hder (y : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D y =
      A.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact A.toContinuousLinearEquiv.hasFDerivAt.fderiv
  have hg : localPullMetric g D hD = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    rw [localPullMetric_inner, hder]
    exact hA y a b
  have h := ricciTensor_localPullMetric g D hD x v w
  rw [hg, hder] at h
  exact h.symm

/-- Full standard orthogonal symmetry forces Ricci at the origin to be a scalar
multiple of the actual metric at the origin, including in dimension zero. -/
theorem exists_ricciTensor_zero_eq_mul_metric_of_orthogonal_invariant
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hg : ∀ A : E ≃ₗᵢ[ℝ] E, ∀ x v w : E,
      g.inner (A x) (A v) (A w) = g.inner x v w) :
    ∃ c : ℝ, ∀ v w : E, ricciTensor g 0 v w = c * g.inner 0 v w := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨0, fun v w => ?_⟩
    rw [Subsingleton.elim v 0]
    erw [map_zero, zero_apply]
    exact (zero_mul _).symm
  | inr h =>
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner 0
    let R : E →L[ℝ] E →L[ℝ] ℝ := ricciTensor g 0
    obtain ⟨a, ha⟩ := G.exists_eq_mul_inner_of_orthogonal_invariant
      (fun A v w => by
        have hh := hg A 0 v w
        erw [A.map_zero] at hh
        exact hh)
    obtain ⟨b, hb⟩ := R.exists_eq_mul_inner_of_orthogonal_invariant
      (fun A v w => by
        have hh := ricciTensor_linearIsometryEquiv g A (hg A) 0 v w
        erw [A.map_zero] at hh
        exact hh)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have ha0 : a ≠ 0 := by
      intro hz
      have hp := g.pos 0 u hu
      change 0 < G u u at hp
      rw [ha, hz, zero_mul] at hp
      exact (lt_irrefl 0) hp
    refine ⟨b / a, fun v w => ?_⟩
    change R v w = b / a * G v w
    rw [hb, ha]
    field_simp

end DifferentialGeometry.Geometry.Curvature
