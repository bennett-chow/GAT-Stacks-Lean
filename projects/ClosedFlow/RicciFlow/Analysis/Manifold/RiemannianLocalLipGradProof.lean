/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCoordKernelLocationLipProof
import RicciFlow.Geometry.Geodesic.FiniteDistance
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # (lip-I): a local Lipschitz bound from a gradient bound on a ball (job J580)

Generic Riemannian geometry, no Ricci-flow input. On a compact manifold with a smooth metric
`g`, a smooth `f` with `|∇f|² ≤ L²` on the open ball `B(x, ρ)` satisfies
`|f(w) - f(x)| ≤ L d(x, w)` for every `w ∈ B(x, ρ)` at finite distance.

The curve argument of the foundation's `Riemannian.lip_of_grad_norm_le`, localized: the
unit-speed minimizing geodesic `γ` from `x` to `w` (`exists_unit_geodesic_of_finite_edist`)
has `d(x, γ t) ≤ t ≤ d(x, w) < ρ` for `t ∈ [0, d(x, w)]`, so it stays in the ball, and there
`|(f ∘ γ)'| = |g(∇f, γ')| ≤ |∇f| |γ'| ≤ L`; the mean value inequality concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Analysis.Manifold

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Local Lipschitz bound from a gradient bound on a ball** (positive dimension). If
`|∇f|² ≤ L²` on `B(x, ρ)` and `w ∈ B(x, ρ)` is at finite distance from `x`, then
`|f(w) - f(x)| ≤ L d(x, w)`. -/
theorem abs_sub_le_mul_edist_of_gradFun_sq_le_on_ball [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} {ρ L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ y, (riemannianEDistOf g x y).toReal < ρ →
      g.inner y (gradFun g f y) (gradFun g f y) ≤ L ^ 2)
    {w : M} (hfin : riemannianEDistOf g x w ≠ ⊤)
    (hw : (riemannianEDistOf g x w).toReal < ρ) :
    |f w - f x| ≤ L * (riemannianEDistOf g x w).toReal := by
  by_cases hxw : x = w
  · subst hxw
    rw [sub_self, abs_zero]
    exact mul_nonneg hL ENNReal.toReal_nonneg
  obtain ⟨γ, hγs, -, h0, hr, hspeed, hdist⟩ :=
    exists_unit_geodesic_of_finite_edist g x w hxw hfin
  have hr0 : 0 ≤ (riemannianEDistOf g x w).toReal := ENNReal.toReal_nonneg
  set r : ℝ := (riemannianEDistOf g x w).toReal with hr_def
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (γ s))
      (NormedSpace.fromTangentSpace (f (γ t))
        (mfderiv I 𝓘(ℝ, ℝ) f (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t
            (DifferentialGeometry.Analysis.Calculus.realTangentOne t)))) t := fun t =>
    DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along I f γ t
      ((hf (γ t)).mdifferentiableAt (by simp)) ((hγs t).mdifferentiableAt (by simp))
  have hbound : ∀ t ∈ Ico 0 r,
      ‖NormedSpace.fromTangentSpace (f (γ t))
        (mfderiv I 𝓘(ℝ, ℝ) f (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t
            (DifferentialGeometry.Analysis.Calculus.realTangentOne t)))‖ ≤ L := by
    intro t ht
    have hin : (riemannianEDistOf g x (γ t)).toReal < ρ := by
      have h2 : (riemannianEDistOf g x (γ t)).toReal ≤ |t| :=
        ENNReal.toReal_le_of_le_ofReal (abs_nonneg t) (hdist t)
      rw [abs_of_nonneg ht.1] at h2
      linarith [ht.2]
    let v : TangentSpace I (γ t) := mfderiv 𝓘(ℝ, ℝ) I γ t
      (DifferentialGeometry.Analysis.Calculus.realTangentOne t)
    have hvv : g.inner (γ t) v v = 1 := hspeed t
    have hdu : mfderiv I 𝓘(ℝ, ℝ) f (γ t) v = g.inner (γ t) (gradFun g f (γ t)) v :=
      (inner_gradFun g f (γ t) v).symm
    have hcs := abs_inner_le_sqrt_mul_sqrt g (γ t) (gradFun g f (γ t)) v
    have hgg : Real.sqrt (g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))) ≤ L := by
      calc Real.sqrt (g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t)))
          ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (hgrad (γ t) hin)
        _ = L := Real.sqrt_sq hL
    calc ‖NormedSpace.fromTangentSpace (f (γ t)) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) v)‖
        = |g.inner (γ t) (gradFun g f (γ t)) v| := by
          rw [hdu]
          rfl
      _ ≤ Real.sqrt (g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))) *
          Real.sqrt (g.inner (γ t) v v) := hcs
      _ ≤ L * 1 := by
          rw [hvv, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_right hgg zero_le_one
      _ = L := mul_one L
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => f (γ s))
    (C := L) (fun t _ => (hderiv t).hasDerivWithinAt) hbound r ⟨hr0, le_rfl⟩
  simpa only [h0, hr, Real.norm_eq_abs, sub_zero] using hmv

end Generic

/-- **(lip-I) `RiemannianLocalLipOfGradBoundStatement`.** On a closed connected manifold with a
smooth metric `g`, a smooth `f` with `|∇f|² ≤ L²` on `B(x, ρ)` satisfies
`|f(w) - f(x)| ≤ L d(x, w)` for every `w ∈ B(x, ρ)`. Distances are finite by connectedness; in
dimension zero the manifold is a point. -/
theorem riemannianLocalLipOfGradBound.{u, uE} {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    RicciFlow.Bamler.Structure.RiemannianLocalLipOfGradBoundStatement.{u} E := by
  intro M _ _ _ _ _ _ g f hf x ρ L hL hgrad w hw
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
    have : DiscreteTopology M := ChartedSpace.discreteTopology E M
    have : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    rw [Subsingleton.elim w x, sub_self, abs_zero]
    exact mul_nonneg hL ENNReal.toReal_nonneg
  · have : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact abs_sub_le_mul_edist_of_gradFun_sq_le_on_ball g hf hL hgrad
      (riemannianEDistOf_ne_top_of_preconnected g x w) hw

end RicciFlow.Analysis.Manifold
