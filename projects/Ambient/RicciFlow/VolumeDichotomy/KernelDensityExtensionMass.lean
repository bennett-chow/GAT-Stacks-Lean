/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelDensityExtension
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Mass of a cutoff coordinate density extended by zero

The extension used for compact-open kernel convergence has exactly the local
cutoff mass. In particular it is a subprobability whenever the actual local
coordinate kernel is a subprobability. This prevents the representative
construction from adding any mass outside the comparison image.
-/
noncomputable section
open Set Function MeasureTheory Topology
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Exact mass identity for the globally continuous representative. No
continuity or integrability hypothesis is needed for this nonnegative identity. -/
theorem cutoffExtendedKernelDensity_lintegral
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ) (m : Measure X) :
    ∫⁻ x, cutoffExtendedKernelDensity U χ f x ∂m =
      ∫⁻ x : U, ENNReal.ofReal (χ x * f x) ∂m.comap (Subtype.val : U → X) := by
  have hs : Function.support (cutoffExtendedKernelDensity U χ f) ⊆ U := by
    intro x hx
    by_contra h
    exact hx (cutoffExtendedKernelDensity_eq_zero U χ f h)
  rw [← setLIntegral_eq_of_support_subset hs,
    ← lintegral_subtype_comap U.isOpen.measurableSet (cutoffExtendedKernelDensity U χ f)]
  apply lintegral_congr
  intro x
  exact cutoffExtendedKernelDensity_apply U χ f x

/-- Compact cutoff and extension preserve the original local subprobability
bound. The mass input concerns the uncut local kernel density only. -/
theorem cutoffExtendedKernelDensity_mass_le_one
    (U : TopologicalSpace.Opens X) (χ f : U → ℝ) (m : Measure X)
    (hχ : ∀ x, χ x ≤ 1) (hf : ∀ x, 0 ≤ f x)
    (hmass : ∫⁻ x : U, ENNReal.ofReal (f x) ∂m.comap (Subtype.val : U → X) ≤ 1) :
    ∫⁻ x, cutoffExtendedKernelDensity U χ f x ∂m ≤ 1 := by
  rw [cutoffExtendedKernelDensity_lintegral]
  exact (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (hf x) (hχ x)))).trans hmass

end RicciFlow.VolumeDichotomy
