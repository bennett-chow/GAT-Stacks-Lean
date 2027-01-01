/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Transport of truncated entropy along a signed kernel translation

The pole moves in the positive later gradient direction. The earlier
directional derivative therefore enters the transport equation with a minus
sign, also after composition with a scalar entropy profile.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Every differentiable function of the kernel obeys the same spatial
translation equation along the later-pole curve. -/
theorem closedLine_transport_scalar_kernel_profile (K : ℝ → M → ℝ) {s : ℝ} {x : M}
    (v : TangentSpace I x) {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (K s x))
    (hx : MDifferentiableAt I 𝓘(ℝ) (K s) x)
    (ht : HasDerivAt (fun t => K t x) (-mvfderiv I (K s) x v) s) :
    HasDerivAt (fun t => G (K t x)) (-mvfderiv I (fun y => G (K s y)) x v) s := by
  have chain := mvfderiv_comp_apply (I := 𝓘(ℝ)) (I' := I)
    (f := K s) (g := G) x hG.mdifferentiableAt hx v
  rw [mvfderiv_real_model_eq_fderiv, hG.hasDerivAt.hasFDerivAt.fderiv,
    ← mvfderiv_real_eq_mfderiv I (K s) x v] at chain
  apply (hG.hasDerivAt.comp s ht).congr_deriv
  simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at chain
  rw [chain]
  ring

/-- For positive heat normalization and a smooth cutoff vanishing near zero,
the truncated logarithmic entropy density is smooth even where the kernel
vanishes. This permits differentiation of the actual truncated integrand. -/
theorem closedLine_truncated_entropy_profile_smooth {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (zero : ∀ z < δ, η z = 0) :
    ContDiff ℝ ∞ (fun z => -Real.log (c * z) * η (c * z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have e : ∀ᶠ q : ℝ in 𝓝 0, c * q < δ :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (Iio_mem_nhds (show c * (0 : ℝ) < δ by simpa using hδ))
    filter_upwards [e] with q hq
    simp only [zero _ hq, mul_zero]
  · exact (((contDiffAt_const.mul contDiffAt_id).log (mul_ne_zero hc.ne' hz)).neg).mul
      (hη.contDiffAt.comp z (contDiffAt_const.mul contDiffAt_id))

end RicciFlow.VolumeDichotomy
