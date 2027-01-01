/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Continuous actual derivatives on a closed interval

A continuous curve and a continuous candidate equal to its genuine interior
derivative have the corresponding one-sided derivatives at both endpoints.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous interior derivatives extend to genuine derivatives within the
closed interval at every point, including its two one-sided endpoints. -/
theorem hasDerivWithinAt_Icc_of_continuous_derivative {f f' : ℝ → F} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hc' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have hlim := (hc' a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hab] at hlim
    have hlim' : Tendsto (deriv f) (𝓝[>] a) (𝓝 (f' a)) :=
      hlim.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
        (fun u hu => (hd u hu).deriv.symm))
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hc a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab) hlim').mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le ht.2 with he | htb
  · subst t
    have hlim := (hc' b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hab] at hlim
    have hlim' : Tendsto (deriv f) (𝓝[<] b) (𝓝 (f' b)) :=
      hlim.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
        (fun u hu => (hd u hu).deriv.symm))
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hc b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT hab) hlim').mono Icc_subset_Iic_self
  exact (hd t ⟨hat, htb⟩).hasDerivWithinAt

/-- The same hypotheses give genuine C1 regularity on the closed interval. -/
theorem contDiffOn_one_Icc_of_continuous_derivative {f f' : ℝ → F} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hc' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) : ContDiffOn ℝ 1 f (Icc a b) := by
  have hh := hasDerivWithinAt_Icc_of_continuous_derivative hab hc hc' hd
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun t ht => (hh t ht).differentiableWithinAt, ?_⟩
  apply hc'.congr
  intro t ht
  exact (hh t ht).derivWithin ((uniqueDiffOn_Icc hab) t ht)

end RicciFlow.Analysis.Calculus
