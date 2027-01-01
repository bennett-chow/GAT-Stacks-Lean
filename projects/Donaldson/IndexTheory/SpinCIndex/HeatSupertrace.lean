import IndexTheory.SpinCIndex.SmoothSpectralTrace

/-!
# Chiral supertrace of the original energy heat families

The two original smooth differentials are formally paired and embedded through
their actual energy cores. Nonzero spectral cancellation, original spectrum
reindexing and the analytic trace theorem give the smooth kernel difference.
Only one chirality's heat summability is assumed. The geometric Fredholm
cokernel comparison remains a separate Pro producer.
-/

noncomputable section

open ContinuousLinearMap Module.End
open scoped NNReal

namespace IndexTheory.SpinCIndex

variable {κp κm Ep Em Vp Vm Hp Hm : Type*}
  [NormedAddCommGroup Ep] [InnerProductSpace ℂ Ep]
  [NormedAddCommGroup Em] [InnerProductSpace ℂ Em]
  [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm] [CompleteSpace Vm]
  [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace ℂ Hm] [CompleteSpace Hm]

/-- The original heat supertrace is the difference of the original smooth
chiral kernels. No characteristic number or asserted index formula enters. -/
theorem energyHeat_supertrace_eq_smooth_kernel_difference
    (ip : Vp →L[ℂ] Hp) (Dp : Vp →L[ℂ] Hm)
    (im : Vm →L[ℂ] Hm) (Dm : Vm →L[ℂ] Hp)
    (f : Ep →ₗ[ℂ] Em) (g : Em →ₗ[ℂ] Ep)
    (Cp : SmoothEnergyCore ip Dp f g) (Cm : SmoothEnergyCore im Dm g f)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖ip v‖ ^ 2 + ‖Dp v‖ ^ 2)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖im v‖ ^ 2 + ‖Dm v‖ ^ 2)
    (hcp : IsCompactOperator ip) (hcm : IsCompactOperator im)
    (hdp : DenseRange ip) (hdm : DenseRange im)
    (hrp : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace ip Dp r,
      ∃ x, Cp.lift x = (u : Vp))
    (hrm : ∀ r : ℝ, 0 ≤ r → ∀ u : weakEnergyEigenspace im Dm r,
      ∃ x, Cm.lift x = (u : Vm))
    (ep : HilbertBasis κp ℂ Hp) (em : HilbertBasis κm ℂ Hm) (t : ℝ≥0)
    (hs : Summable (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-energyEigenrate ip Dp hp j * t))) :
    (∑' j, inner ℂ (ep j) (energyHeat ip Dp hp hcp hdp t (ep j))) -
      (∑' j, inner ℂ (em j) (energyHeat im Dm hm hcm hdm t (em j))) =
        (Module.finrank ℂ f.ker : ℂ) - (Module.finrank ℂ g.ker : ℂ) := by
  let w : ℝ → ℝ := fun r => Real.exp (-r * t)
  have hsp := (Cp.hasSum_weighted_smooth_multiplicities hp hdp hrp w hs).summable
  have hsm := (summable_weighted_eigenspace_finrank_iff f g w).mp hsp
  have hmodem := (Cm.summable_weighted_modes_iff hm hdm hrm w
    (fun r => (Real.exp_pos _).le)).mpr hsm
  rw [(Cp.energyHeat_hasSum_smooth_multiplicities hp hcp hdp hrp ep t hs).tsum_eq,
    (Cm.energyHeat_hasSum_smooth_multiplicities hm hcm hdm hrm em t hmodem).tsum_eq]
  have hcancel := tsum_weighted_eigenspace_finrank_sub f g Cp.formal_pairing w hsp
  have he := congrArg (fun a : ℝ => (a : ℂ)) hcancel
  simpa only [w, mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
    Complex.ofReal_sub, Complex.ofReal_natCast] using he

end IndexTheory.SpinCIndex
