/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.PoissonHessian

/-! # Compact-test integral estimates for the Poisson Hessian bound -/

noncomputable section

open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PoissonHessian

open Geometry.Operator Integral.Measure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem integral_le_setIntegral_compact {K : Set X} (hK : IsCompact K) {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hf0 : ∀ x ∉ K, f x = 0)
    (hbound : ∀ x ∈ K, f x ≤ h x) :
    (∫ x, f x ∂μ) ≤ ∫ x in K, h x ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  exact setIntegral_mono_on (hf.continuousOn.integrableOn_compact hK)
    (hh.continuousOn.integrableOn_compact hK) hK.measurableSet hbound

theorem integral_le_compact_volume {K : Set X} (hK : IsCompact K) {f : X → ℝ} {C : ℝ}
    (hf : Continuous f) (hf0 : ∀ x ∉ K, f x = 0) (hbound : ∀ x ∈ K, f x ≤ C) :
    (∫ x, f x ∂μ) ≤ C * μ.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  have h := setIntegral_mono_on (μ := μ) (hf.continuousOn.integrableOn_compact hK)
    (continuous_const.continuousOn.integrableOn_compact hK) hK.measurableSet hbound
  simpa only [setIntegral_const,smul_eq_mul,mul_comm C] using h

omit [T2Space X] in
theorem setIntegral_le_cutoff {A : Set X} (hA : MeasurableSet A) {f φ : X → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : EqOn φ (fun _ => 1) A) :
    (∫ x in A, f x ∂μ) ≤ ∫ x, φ x * f x ∂μ := by
  apply le_trans _ (setIntegral_le_integral (s := A)
    ((hφ.mul hf).integrable_of_hasCompactSupport hc.mul_right)
    (Eventually.of_forall fun x => mul_nonneg (h0 x) (hf0 x)))
  apply le_of_eq
  exact setIntegral_congr_fun hA (fun x hx => by
    change f x = φ x * f x
    rw [h1 hx,one_mul])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem cutoff_zero_off {g : SmoothRiemannianMetric I M} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {K : Set M} (hs : tsupport φ ⊆ K) {x : M} (hx : x ∉ K) :
    φ x = 0 ∧ ΔG g ⟨φ,hφ⟩ x = 0 ∧ gradFun g φ x = 0 := by
  have hx' : x ∉ tsupport φ := fun h => hx (hs h)
  have hz : φ =ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx'
  refine ⟨image_eq_zero_of_notMem_tsupport hx',?_,gradFun_eq_zero_of_eventuallyEq_zero g hz⟩
  rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hz]
  exact Δ_g_const g 0 x

end DifferentialGeometry.PoissonHessian
