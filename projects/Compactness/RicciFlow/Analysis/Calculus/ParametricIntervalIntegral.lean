/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-!
# Smooth parameter integrals on fixed compact intervals

Local regularity is required only near the compact integration slice. The
all-order extension is constructed internally. Intervals may be reversed or degenerate.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `contDiff_paramIntervalIntegral` from
`curveEnergy_contDiff` in `Geometry/Comparison/Variation/SmoothEnergy.lean`. Changes: a general
integrand on an interval `[a, b]` in place of the curve energy on `[0, L]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Analysis.Calculus
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integration over any fixed interval preserves joint all-order parameter regularity. -/
theorem contDiff_paramIntervalIntegral (f : P × ℝ → F)
    (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun p => ∫ r in a..b, f (p, r)) := by
  by_cases hab : b = a
  · subst b
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : P => (0 : F)))
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hrescale : ContDiff ℝ ∞ (fun p : P × ℝ => f (p.1, (b - a) * p.2 + a)) :=
    hf.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hInt := contDiffOn_paramIntervalIntegral
    (fun p r => f (p, (b - a) * r + a)) hrescale.contDiffOn
  have hsm := (contDiffOn_univ.mp hInt).const_smul (b - a)
  convert hsm using 1
  ext p
  rw [intervalIntegral.integral_comp_mul_add (fun r => f (p, r)) hd]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_smul,
    mul_inv_cancel₀ hd, one_smul]

/-- Smoothness is needed only near the compact integration slice; the extension is produced. -/
theorem contDiffAt_paramIntervalIntegral_of_near_slice
    (f : P × ℝ → F) {a b : ℝ} {p : P} {U : Set (P × ℝ)}
    (hU : IsOpen U) (hsub : ({p} ×ˢ uIcc a b) ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffAt ℝ ∞ (fun q => ∫ r in a..b, f (q, r)) p := by
  obtain ⟨G, hG, _, heq⟩ := Analysis.exists_contDiff_compactSupport_extension_on_isCompact
    (isCompact_singleton.prod isCompact_uIcc) hU hsub hf
  have hevent : ∀ᶠ q in 𝓝 p, ∀ r ∈ uIcc a b, G (q, r) = f (q, r) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually (fun r hr =>
      heq.filter_mono (nhds_le_nhdsSet ⟨mem_singleton p, hr⟩))
  apply (contDiff_paramIntervalIntegral G hG a b).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hevent] with q hq
  exact intervalIntegral.integral_congr (fun r hr => (hq r hr).symm)

omit [CompleteSpace F] in
/-- Differentiation of an actual interval integral under local joint C1 regularity. -/
theorem hasDerivAt_paramIntervalIntegral
    (f : ℝ × ℝ → F) {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    {a b t : ℝ} (hI : uIcc a b ⊆ S) (ht : t ∈ U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ S)) :
    HasDerivAt (fun t => ∫ r in a..b, f (t, r))
      (∫ r in a..b, deriv (fun s => f (s, r)) t) t := by
  have hD := hasFDerivAt_paramInt (fun t r => f (t, r)) U hU a b S hS hI t ht hf
  have hc : ContinuousOn (fun r => fderiv ℝ (fun s => f (s, r)) t) (uIcc a b) := by
    intro r hr
    have hfr : ContDiffAt ℝ 1 f (t, r) :=
      hf.contDiffAt ((hU.prod hS).mem_nhds ⟨ht, hI hr⟩)
    have hd : ContDiffAt ℝ 0 (fun r => fderiv ℝ (fun s => f (s, r)) t) r := by
      apply ContDiffAt.fderiv (n := (1 : WithTop ℕ∞)) (m := (0 : WithTop ℕ∞))
      · exact hfr.comp (r, t) (by fun_prop)
      · fun_prop
      · norm_num
    exact hd.continuousAt.continuousWithinAt
  simpa only [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable, deriv]
    using hD.hasDerivAt

end DifferentialGeometry.Analysis.Calculus
