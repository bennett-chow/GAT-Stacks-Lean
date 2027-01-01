/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LengthVariation

/-! # Two-sided length variation of an actual unit-speed curve -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Along an actual Ricci flow, the absolute time derivative of the length
of a curve which is unit speed at the selected time is bounded by its length
parameter times the Ricci bound along that curve. -/
theorem unit_speed_length_deriv_abs_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t ℓ K : ℝ} (ht : t ∈ D.regular) (hℓ : 0 ≤ ℓ)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hunit : ∀ s ∈ Icc 0 ℓ, (S.base.metric t).inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = 1)
    (hRic : ∀ s ∈ Icc 0 ℓ,
      |ricciTensor (I := I) (S.base.metric t) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))| ≤ K) :
    |deriv (fun r => arcLength (I := I) (S.base.metric r) γ 0 ℓ) t| ≤ K * ℓ := by
  have hv (s : ℝ) (hs : s ∈ Icc 0 ℓ) : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) ≠ 0 := by
    intro hz
    have hh := hunit s hs
    rw [hz, map_zero] at hh
    exact zero_ne_one hh
  rw [(pathLength_timeDeriv_of_ricciFlow S hS hℓ ht γ hγ hv).deriv]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := ℓ) (C := K)
    (f := fun s => -ricciTensor (I := I) (S.base.metric t) (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) /
      Real.sqrt ((S.base.metric t).inner (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))) (by
      intro s hs
      have hs' : s ∈ Icc 0 ℓ := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hℓ] using hs)
      rw [hunit s hs', Real.sqrt_one, div_one, norm_neg, Real.norm_eq_abs]
      exact hRic s hs')
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hℓ] using hnorm

end RicciFlow.Geometry.Flow
