/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelDilationWeight
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # Dilation from separate pole derivatives and the continuous earlier velocity -/
noncomputable section
open Set Filter Function Bamler Bamler.MetricFlow
open scoped Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The two-pole dilation law determines the later derivative continuously near any
nonzero later time. Continuity of the earlier partial and the kernel is sufficient
to obtain a joint derivative at the specified pair. -/
theorem closedKernel_differentiable_at_of_two_pole_law (k A B : ℝ × ℝ → ℝ)
    (c : ℝ) {q : ℝ × ℝ} (ht : q.1 ≠ 0) (hk : ContinuousAt k q) (hb : ContinuousAt B q)
    (df : ∀ᶠ z in 𝓝 q, HasDerivAt (fun t => k (t, z.2)) (A z) z.1 ∧
      HasDerivAt (fun s => k (z.1, s)) (B z) z.2 ∧
      (-z.1) * A z + (-z.2) * B z = c * k z) :
    DifferentiableAt ℝ k q := by
  have rel : A =ᶠ[𝓝 q] fun z => (c*k z - (-z.2)*B z)/(-z.1) := by
    filter_upwards [df,continuous_fst.continuousAt.eventually_ne ht] with z h nz
    apply (eq_div_iff (neg_ne_zero.mpr nz)).mpr
    linarith only [h.2.2,mul_comm (A z) (-z.1)]
  have ha : ContinuousAt A q := (((continuousAt_const.mul hk).sub
    (continuous_snd.continuousAt.neg.mul hb)).div continuous_fst.continuousAt.neg
    (neg_ne_zero.mpr ht)).congr rel.symm
  let U (x y : ℝ) := A (x,y) • ContinuousLinearMap.id ℝ ℝ
  let V (x y : ℝ) := B (x,y) • ContinuousLinearMap.id ℝ ℝ
  have first : ∀ᶠ z in 𝓝 q, HasFDerivAt (fun t => k (t, z.2)) (U z.1 z.2) z.1 := by
    filter_upwards [df] with z hz
    exact hasFDerivAt_iff_hasDerivAt.mpr (by simpa only [U,smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,mul_one] using hz.1)
  have second : ∀ᶠ z in 𝓝 q, HasFDerivAt (fun s => k (z.1, s)) (V z.1 z.2) z.2 := by
    filter_upwards [df] with z hz
    exact hasFDerivAt_iff_hasDerivAt.mpr (by simpa only [V,smul_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul,mul_one] using hz.2.1)
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun x y => k (x,y)) (f₁ := U) (f₂ := V)
    first second (ha.smul continuousAt_const) (hb.smul continuousAt_const)).differentiableAt

/-- Along two actual pole paths in dimension four the quadratic dilation weight is
constant once the separate path derivatives obey the two-pole law in a neighborhood
of every tested time pair and the earlier path derivative is jointly continuous there. -/
theorem regular_kernel_dilation_weight_of_separate_pole_transport {I : Set ℝ}
    (F : MetricFlow.{u} I) (later earlier : ℝ → F.SpaceTime) {s t : ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (connected : IsPreconnected J) :
    let k (q : ℝ × ℝ) := F.regularPartHeatKernel (later q.1) (earlier q.2)
    let A (q : ℝ × ℝ) := deriv (fun a => k (a,q.2)) q.1
    let B (q : ℝ × ℝ) := deriv (fun b => k (q.1,b)) q.2
    (∀ r ∈ J, let q := (r*t,r*s)
      q.1 ≠ 0 ∧ ContinuousAt k q ∧ ContinuousAt B q ∧
      ∀ᶠ z in 𝓝 q, HasDerivAt (fun a => k (a,z.2)) (A z) z.1 ∧
        HasDerivAt (fun b => k (z.1,b)) (B z) z.2 ∧
        (-z.1)*A z + (-z.2)*B z = 2*k z) →
    ∀ a ∈ J, ∀ b ∈ J, a^2*k (a*t,a*s) = b^2*k (b*t,b*s) := by
  intro k A B hyp
  apply regular_kernel_dilation_weight_of_two_point_derivatives F later earlier hJ connected
  · intro r hr
    obtain ⟨ne,hk,hb,df⟩ := hyp r hr
    exact closedKernel_differentiable_at_of_two_pole_law k A B 2 ne hk hb df
  · intro r hr
    exact (mem_of_mem_nhds (hyp r hr).2.2.2).2.2

end RicciFlow.VolumeDichotomy
