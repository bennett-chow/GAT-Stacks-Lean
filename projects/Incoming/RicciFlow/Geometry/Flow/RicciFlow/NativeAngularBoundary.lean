/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleAverage
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedChartMeasure

/-! # Averaging boundary values in the uniform norm -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A convex family with a nonnegative value somewhere retains
this property after averaging a continuous path of its members. -/
def nativeAngularBoundaryContract : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : Set C(K, ℝ)), Convex ℝ S → (∀ f ∈ S, ∃ z, 0 ≤ f z) →
    ∀ F : ℝ → C(K, ℝ), Continuous F → (∀ t, F t ∈ S) →
      ∃ z, 0 ≤ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, F t z

/-- The averaging and the choice of point occur in this order. -/
theorem native_angular_boundary : nativeAngularBoundaryContract := by
  intro K _ _ S hS hm F hc hF
  let J := Ioc (0 : ℝ) (2 * Real.pi)
  have hJ : volume.real J = 2 * Real.pi := by
    rw [Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
  have h0 : volume J ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hJ
  have hi : IntegrableOn F J volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let A := ⨍ t in J, F t ∂volume
  have ha : A ∈ closure S :=
    hS.set_average_mem_closure h0 (measure_Ioc_lt_top.ne) (ae_of_all _ hF) hi
  have he (z : K) : A z = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, F t z := by
    unfold A
    rw [setAverage_eq, hJ, ContinuousMap.smul_apply, ContinuousMap.integral_apply hi,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  obtain ⟨w, -⟩ := hm _ (hF 0)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn
    ⟨w, mem_univ w⟩ A.continuous.continuousOn
  refine ⟨x, ?_⟩
  rw [← he]
  by_contra! hn
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp ha _ (neg_pos.mpr hn)
  obtain ⟨y, hy⟩ := hm g hg
  have h : dist (A y) (g y) < -A x := lt_of_le_of_lt
    (ContinuousMap.dist_apply_le_dist y) hd
  rw [Real.dist_eq] at h
  linarith only [(abs_lt.mp h).1, hy, show A y ≤ A x from hx (mem_univ y)]

end DifferentialGeometry.PDE.RicciFlow
end
