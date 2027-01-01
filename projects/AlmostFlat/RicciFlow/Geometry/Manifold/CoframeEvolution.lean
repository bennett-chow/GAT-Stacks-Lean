/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeVariation
import RicciFlow.Analysis.NormedAlgebra.LinearEvolution

/-! # Exact coframe transport along a constant-coefficient evolution

An actual smooth family with constant logarithmic time velocity transports
its transverse coframe by the operator exponential, with the negative
adjoint sign. The evolution and its derivative are the supplied actual maps.
-/

noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

/-- Exact transverse coframe evolution for an actual smooth family with
constant logarithmic time component. No group law or transport identity is
assumed; the operator exponential is obtained from the actual variation ODE. -/
theorem coframe_pullback_parameter_eq_exp
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) = omega y)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (γ : ℝ × P → M) (v : E) {U : Set P} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × P) I ∞ γ (univ ×ˢ U))
    (hode : ∀ q ∈ univ ×ˢ U,
      omega (γ q) (mfderiv 𝓘(ℝ, ℝ × P) I γ q (1, 0)) = v)
    {x : P} (hx : x ∈ U) (w : P) (t : ℝ) :
    omega (γ (t, x)) (mfderiv 𝓘(ℝ, ℝ × P) I γ (t, x) (0, w)) =
      NormedSpace.exp (t • -(B v))
        (omega (γ (0, x)) (mfderiv 𝓘(ℝ, ℝ × P) I γ (0, x) (0, w))) := by
  refine ContinuousLinearMap.eq_exp_smul_of_hasDerivAt (-(B v))
    (fun s => omega (γ (s, x)) (mfderiv 𝓘(ℝ, ℝ × P) I γ (s, x) (0, w))) ?_ t
  intro s
  have hd := hasDerivAt_coframe_pullback_parameter f hcover theta htheta omega hf B hMC
    γ (fun _ => v) (isOpen_univ.prod hU) hγ hode ⟨mem_univ s, hx⟩ w
  simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub, _root_.neg_apply]
    using hd

end LocalCoframe
