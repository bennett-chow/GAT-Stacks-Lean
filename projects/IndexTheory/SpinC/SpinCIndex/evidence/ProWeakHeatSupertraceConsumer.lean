import SpinCIndex.evidence.ProWeakSpectralReindexConsumer
import IndexTheory.SpinCIndex.HeatTrace

/-! Spectral cancellation on the ORIGINAL weak form domains. The analytic
trace is the diagonal trace of the original energy heat family in any Hilbert
basis. Smooth representatives and characteristic numbers are not inputs. -/

noncomputable section
open ContinuousLinearMap Module.End
open scoped NNReal
namespace IndexTheory.SpinCIndex.ProWeakHeatSupertraceConsumer

variable {Vp Vm Hp Hm : Type*}
  [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [NormedAddCommGroup Vm] [InnerProductSpace ℂ Vm]
  [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace ℂ Hm]
  (ip : Vp →L[ℂ] Hp) (Dp : Vp →L[ℂ] Hm)
  (im : Vm →L[ℂ] Hm) (Dm : Vm →L[ℂ] Hp)
  (hp : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖ip v‖ ^ 2 + ‖Dp v‖ ^ 2)
  (hm : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖im v‖ ^ 2 + ‖Dm v‖ ^ 2)
  (hpair : ∀ r : ℝ, 0 < r →
    Module.finrank ℂ (weakEnergyEigenspace ip Dp r) =
      Module.finrank ℂ (weakEnergyEigenspace im Dm r))

include hp hm hpair

/-- Positive rates pair by the supplied original-domain theorem, and both
negative-rate spaces vanish by their actual energy identities. -/
theorem weak_finrank_eq_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    Module.finrank ℂ (weakEnergyEigenspace ip Dp r) =
      Module.finrank ℂ (weakEnergyEigenspace im Dm r) := by
  rcases lt_or_gt_of_ne hr with hn | hp'
  · rw [weakEnergyEigenspace_eq_bot_of_neg ip Dp hp hn,
      weakEnergyEigenspace_eq_bot_of_neg im Dm hm hn]
    simp
  · exact hpair r hp'

/-- Equality away from zero transports summability of the actual weak
complex multiplicities, for arbitrary real weights. -/
theorem summable_weighted_weak_finrank_iff (w : ℝ → ℝ) :
    Summable (fun r : ℝ => w r *
      (Module.finrank ℂ (weakEnergyEigenspace ip Dp r) : ℝ)) ↔
    Summable (fun r : ℝ => w r *
      (Module.finrank ℂ (weakEnergyEigenspace im Dm r) : ℝ)) := by
  apply summable_congr_cofinite
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℝ)] with r hr
  rw [weak_finrank_eq_of_ne_zero ip Dp im Dm hp hm hpair hr]

/-- Subtracting the convergent weak multiplicity sums leaves precisely the
original first-order kernel difference. No smooth kernel comparison occurs. -/
theorem tsum_weighted_weak_finrank_sub (w : ℝ → ℝ)
    (hplus : Summable (fun r : ℝ => w r *
      (Module.finrank ℂ (weakEnergyEigenspace ip Dp r) : ℝ))) :
    (∑' r : ℝ, w r * (Module.finrank ℂ (weakEnergyEigenspace ip Dp r) : ℝ)) -
      (∑' r : ℝ, w r * (Module.finrank ℂ (weakEnergyEigenspace im Dm r) : ℝ)) =
      w 0 * ((Module.finrank ℂ Dp.ker : ℝ) - (Module.finrank ℂ Dm.ker : ℝ)) := by
  have hminus := (summable_weighted_weak_finrank_iff ip Dp im Dm hp hm hpair w).mp hplus
  rw [← hplus.tsum_sub hminus]
  calc
    _ = w 0 * (Module.finrank ℂ (weakEnergyEigenspace ip Dp 0) : ℝ) -
        w 0 * (Module.finrank ℂ (weakEnergyEigenspace im Dm 0) : ℝ) := by
      apply tsum_eq_single (0 : ℝ)
      intro r hr
      rw [weak_finrank_eq_of_ne_zero ip Dp im Dm hp hm hpair hr, sub_self]
    _ = _ := by rw [weakEnergyEigenspace_zero, weakEnergyEigenspace_zero, mul_sub]

omit hm hpair

variable [CompleteSpace Vp] [CompleteSpace Vm] [CompleteSpace Hp] [CompleteSpace Hm]

omit [CompleteSpace Vm] in
/-- The original heat diagonal trace equals its original weak multiplicity
sum, with absolute convergence and an arbitrary complex Hilbert basis. -/
theorem energyHeat_hasSum_weak_multiplicities {κ : Type*}
    (hcp : IsCompactOperator ip) (hdp : DenseRange ip)
    (ep : HilbertBasis κ ℂ Hp) (t : ℝ≥0)
    (hs : Summable (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-energyEigenrate ip Dp hp j * t))) :
    HasSum (fun j => inner ℂ (ep j) (energyHeat ip Dp hp hcp hdp t (ep j)))
      ((∑' r : ℝ, Real.exp (-r * t) *
        (Module.finrank ℂ (weakEnergyEigenspace ip Dp r) : ℝ) : ℝ) : ℂ) := by
  have he := (ProWeakSpectralReindexConsumer.hasSum_weighted_weak_multiplicities
    ip Dp hp hdp (fun r => Real.exp (-r * t)) hs).tsum_eq
  rw [he]
  exact energyHeat_hasSum_diagonal ip Dp hp hcp hdp ep t hs

include hp hm hpair

/-- McKean--Singer cancellation on the original weak domains. The same
complex heat families have supertrace equal to the same first-order kernel
difference; positive-rate pairing and one chirality's summability suffice. -/
theorem energyHeat_supertrace_eq_weak_kernel_difference {κp κm : Type*}
    (hcp : IsCompactOperator ip) (hcm : IsCompactOperator im)
    (hdp : DenseRange ip) (hdm : DenseRange im)
    (ep : HilbertBasis κp ℂ Hp) (em : HilbertBasis κm ℂ Hm) (t : ℝ≥0)
    (hs : Summable (fun j : EnergyEigenmode ip Dp hp =>
      Real.exp (-energyEigenrate ip Dp hp j * t))) :
    (∑' j, inner ℂ (ep j) (energyHeat ip Dp hp hcp hdp t (ep j))) -
      (∑' j, inner ℂ (em j) (energyHeat im Dm hm hcm hdm t (em j))) =
      (Module.finrank ℂ Dp.ker : ℂ) - (Module.finrank ℂ Dm.ker : ℂ) := by
  let w : ℝ → ℝ := fun r => Real.exp (-r * t)
  have hsp := (ProWeakSpectralReindexConsumer.hasSum_weighted_weak_multiplicities
    ip Dp hp hdp w hs).summable
  have hsm := (summable_weighted_weak_finrank_iff ip Dp im Dm hp hm hpair w).mp hsp
  have hmodem := (ProWeakSpectralReindexConsumer.summable_weighted_modes_iff
    im Dm hm hdm w (fun r => (Real.exp_pos _).le)).mpr hsm
  rw [(energyHeat_hasSum_weak_multiplicities ip Dp hp hcp hdp ep t hs).tsum_eq,
    (energyHeat_hasSum_weak_multiplicities im Dm hm hcm hdm em t hmodem).tsum_eq]
  have hcancel := tsum_weighted_weak_finrank_sub ip Dp im Dm hp hm hpair w hsp
  have he := congrArg (fun a : ℝ => (a : ℂ)) hcancel
  simpa only [w, mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
    Complex.ofReal_sub, Complex.ofReal_natCast] using he

#check @weak_finrank_eq_of_ne_zero
#print axioms weak_finrank_eq_of_ne_zero
#check @summable_weighted_weak_finrank_iff
#print axioms summable_weighted_weak_finrank_iff
#check @tsum_weighted_weak_finrank_sub
#print axioms tsum_weighted_weak_finrank_sub
#check @energyHeat_hasSum_weak_multiplicities
#print axioms energyHeat_hasSum_weak_multiplicities
#check @energyHeat_supertrace_eq_weak_kernel_difference
#print axioms energyHeat_supertrace_eq_weak_kernel_difference

end IndexTheory.SpinCIndex.ProWeakHeatSupertraceConsumer
