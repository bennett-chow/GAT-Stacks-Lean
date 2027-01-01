import Continuation.DiracHeat.Analysis.WeakEnergyEigenspace
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite weighted cancellation, without any infinite-series or trace assumption. -/
namespace Smoothability.DiracSpectralPairing

/-- Matching nonzero multiplicities leave exactly the zero-mode difference. -/
theorem finite_weighted_cancellation (S : Finset ℝ) (h0 : 0 ∈ S)
    (p n : ℝ → ℕ) (hpn : ∀ r ∈ S, r ≠ 0 → p r = n r)
    (weight : ℝ → ℂ) (hw : weight 0 = 1) :
    ∑ r ∈ S, weight r * ((p r : ℂ) - (n r : ℂ)) = (p 0 : ℂ) - (n 0 : ℂ) := by
  classical
  calc
    _ = weight 0 * ((p 0 : ℂ) - (n 0 : ℂ)) := Finset.sum_eq_single 0
      (fun r hr hne => by rw [hpn r hr hne, sub_self, mul_zero])
      (fun hn => (hn h0).elim)
    _ = _ := by rw [hw, one_mul]
section WeakEnergy
open ContinuousLinearMap
variable {V W H K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Actual weak energy multiplicity cancellation and the actual zero-mode index
formula together identify each finite weighted sum with that same index. -/
theorem finite_weakEnergy_weighted_index
    (i : V →L[ℂ] H) (j : W →L[ℂ] K) (D : V →L[ℂ] K) (E : W →L[ℂ] H)
    (hpn : ∀ r : ℝ, r ≠ 0 → Module.finrank ℂ (weakEnergyEigenspace i D r) =
      Module.finrank ℂ (weakEnergyEigenspace j E r))
    (hindex : D.toLinearMap.index = (Module.finrank ℂ D.ker : ℤ) - Module.finrank ℂ E.ker)
    (S : Finset ℝ) (h0 : 0 ∈ S) (weight : ℝ → ℂ) (hw : weight 0 = 1) :
    (∑ r ∈ S, weight r * ((Module.finrank ℂ (weakEnergyEigenspace i D r) : ℂ) -
      (Module.finrank ℂ (weakEnergyEigenspace j E r) : ℂ))) = (D.toLinearMap.index : ℂ) := by
  have h := finite_weighted_cancellation S h0
    (fun r => Module.finrank ℂ (weakEnergyEigenspace i D r))
    (fun r => Module.finrank ℂ (weakEnergyEigenspace j E r))
    (fun r _ hr => hpn r hr) weight hw
  rw [weakEnergyEigenspace_zero, weakEnergyEigenspace_zero] at h
  have hi := congrArg (fun z : ℤ => (z : ℂ)) hindex
  exact h.trans (by simpa only [Int.cast_sub, Int.cast_natCast] using hi.symm)
end WeakEnergy
end Smoothability.DiracSpectralPairing
