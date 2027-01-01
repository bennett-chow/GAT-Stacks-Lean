/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFTC
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Actual smooth compact time tests and localization of the heat defect -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions
namespace RicciFlow.VolumeDichotomy

/-- The literal distributional time defect on an actual smooth compactly
supported time test. The sign convention is `U' = q`. -/
def weakHeatTimeDefect {Ω : Opens ℝ} (U q : ℝ → ℝ) (φ : 𝓓(Ω, ℝ)) : ℝ :=
  ∫ t, U t * deriv (φ : ℝ → ℝ) t + q t * φ t

/-- Ordinary derivatives localize on every open time set. -/
theorem weakHeatTime_deriv_eqOn_open {J : Set ℝ} (hJ : IsOpen J) {f g : ℝ → ℝ}
    (hfg : EqOn f g J) : EqOn (deriv f) (deriv g) J := by
  intro t ht
  have heq : f =ᶠ[𝓝 t] g := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact hfg hs
  exact heq.deriv_eq

/-- Restriction of a test to a smaller open time domain retains exactly the
same scalar function and its ordinary derivatives. -/
def weakHeatTimeRestrictTest {Ω J : Opens ℝ} (φ : 𝓓(Ω, ℝ))
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ J) : 𝓓(J, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩

@[simp] theorem weakHeatTimeRestrictTest_coe {Ω J : Opens ℝ} (φ : 𝓓(Ω, ℝ))
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ J) :
    (weakHeatTimeRestrictTest φ hφ : ℝ → ℝ) = φ := rfl

/-- Both a test and its derivative vanish outside its topological support,
so the weak defect depends only on the coefficient germs along that support. -/
theorem weakHeatTimeDefect_locality {Ω : Opens ℝ} {U q V p : ℝ → ℝ} (φ : 𝓓(Ω, ℝ))
    {J : Set ℝ} (hφ : tsupport (φ : ℝ → ℝ) ⊆ J)
    (hU : EqOn U V J) (hq : EqOn q p J) :
    weakHeatTimeDefect U q φ = weakHeatTimeDefect V p φ := by
  unfold weakHeatTimeDefect
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ J
  · rw [hU ht, hq ht]
  · have htφ : t ∉ tsupport (φ : ℝ → ℝ) := fun h => ht (hφ h)
    rw [image_eq_zero_of_notMem_tsupport htφ, deriv_of_notMem_tsupport htφ]
    ring

/-- A test supported strictly between the endpoints reduces the global
distributional pairing to its literal interval pairing. -/
theorem weakHeatTimeDefect_eq_intervalPairing {Ω : Opens ℝ} {U q : ℝ → ℝ}
    (φ : 𝓓(Ω, ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Ioo a b) :
    weakHeatTimeDefect U q φ = weakHeatTimeIntervalPairing U q φ a b := by
  have hzero (t : ℝ) (ht : t ∉ Ioc a b) :
      U t * deriv (φ : ℝ → ℝ) t + q t * φ t = 0 := by
    have htφ : t ∉ tsupport (φ : ℝ → ℝ) :=
      fun h => ht ⟨(hφ h).1, (hφ h).2.le⟩
    rw [image_eq_zero_of_notMem_tsupport htφ, deriv_of_notMem_tsupport htφ]
    ring
  unfold weakHeatTimeDefect weakHeatTimeIntervalPairing
  rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

/-- A proved FTC annihilates all actual smooth compact time tests supported
inside the selected time interval. -/
theorem weakHeatTimeDefect_eq_zero_of_FTC {Ω : Opens ℝ} {U q : ℝ → ℝ}
    (φ : 𝓓(Ω, ℝ)) {a b : ℝ} (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hFTC : ∀ t ∈ Icc a b, (∫ s in a..t, q s) = U t - U a)
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Ioo a b) : weakHeatTimeDefect U q φ = 0 := by
  rw [weakHeatTimeDefect_eq_intervalPairing φ hab hφ]
  apply weakHeatTime_intervalPairing_eq_zero_of_FTC hab hq hFTC
    (φ.contDiff.of_le (by simp))
  · exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (hφ h).1)
  · exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (hφ h).2)

end RicciFlow.VolumeDichotomy
