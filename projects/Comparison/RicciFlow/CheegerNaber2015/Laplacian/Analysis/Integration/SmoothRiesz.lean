/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Positive functionals on the canonical smooth compact tests are measures. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology CompactlySupported
namespace DifferentialGeometry
open Integral.L2 Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive linear functional on the existing space of compactly supported
smooth functions is represented by an actual regular measure finite on compact
sets. No continuity or measure-representation premise is required. -/
theorem exists_regular_measure_of_positive_smooth_functional
    (L : compactlySupportedSmoothFunctions I M →ₗ[ℝ] ℝ)
    (hL : ∀ φ : compactlySupportedSmoothFunctions I M, (∀ x, 0 ≤ φ.1 x) → 0 ≤ L φ) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ φ : compactlySupportedSmoothFunctions I M, (∫ x, φ.1 x ∂ν) = L φ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let j : compactlySupportedSmoothFunctions I M →ₗ[ℝ] C_c(M, ℝ) :=
    { toFun := fun φ => ⟨⟨φ.1, φ.1.contMDiff.continuous⟩, φ.2⟩
      map_add' := by intro φ ψ; ext x; rfl
      map_smul' := by intro c φ; ext x; rfl }
  have hj : Function.Injective j := by
    intro φ ψ h
    apply Subtype.ext
    ext x
    exact congrArg (fun f : C_c(M, ℝ) => f x) h
  let e := LinearEquiv.ofInjective j hj
  let F : C_c(M, ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range j, L.comp e.symm.toLinearMap⟩
  let P : PointedCone ℝ C_c(M, ℝ) :=
    { carrier := {f | ∀ x, 0 ≤ f x}
      zero_mem' := by intro x; exact le_refl 0
      add_mem' := by intro a b ha hb x; exact add_nonneg (ha x) (hb x)
      smul_mem' := by
        intro c f hf x
        exact mul_nonneg c.property (hf x) }
  have hpos : ∀ x : F.domain, (x : C_c(M, ℝ)) ∈ P →
      0 ≤ F x := by
    intro x hx
    change 0 ≤ L (e.symm x)
    apply hL
    intro y
    have heq : j (e.symm x) = (x : C_c(M, ℝ)) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    have hh := congrArg (fun f : C_c(M, ℝ) => f y) heq
    change (e.symm x).1 y = (x : C_c(M, ℝ)) y at hh
    rw [hh]
    exact hx y
  have hcofinal : ∀ y : C_c(M, ℝ), ∃ x : F.domain,
      (x : C_c(M, ℝ)) + y ∈ P := by
    intro y
    obtain ⟨χ, hχ, hχc, hχone, _, hχ01⟩ :=
      exists_mfd_bump (I := I) y.hasCompactSupport isOpen_univ (subset_univ _)
    let C := ‖y.toBoundedContinuousFunction‖
    let φ : compactlySupportedSmoothFunctions I M :=
      ⟨⟨fun z => C * χ z, contMDiff_const.mul hχ⟩, hχc.mul_left⟩
    refine ⟨⟨j φ, ⟨φ, rfl⟩⟩, ?_⟩
    intro z
    change 0 ≤ C * χ z + y z
    by_cases hz : z ∈ tsupport y
    · have hc : χ z = 1 := hχone.self_of_nhdsSet hz
      rw [hc, mul_one]
      have hb : |y z| ≤ C := y.toBoundedContinuousFunction.norm_coe_le_norm z
      linarith [(abs_le.mp hb).1]
    · rw [image_eq_zero_of_notMem_tsupport hz, add_zero]
      exact mul_nonneg (norm_nonneg _) (hχ01 (mem_range_self z)).1
  obtain ⟨G, hG, hG0⟩ := riesz_extension (P) F hpos hcofinal
  let Λ : C_c(M, ℝ) →ₚ[ℝ] ℝ :=
    { toLinearMap := G
      monotone' := by
        intro a b hab
        have hh := hG0 (b - a) (sub_nonneg.mpr hab)
        rw [map_sub] at hh
        exact sub_nonneg.mp hh }
  let ν := RealRMK.rieszMeasure Λ
  have hfinite : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨χ, hχ, hχc, hχone, _, hχ01⟩ :=
      exists_mfd_bump (I := I) hK isOpen_univ (subset_univ _)
    let f : C_c(M, ℝ) := ⟨⟨χ, hχ.continuous⟩, hχc⟩
    exact (RealRMK.rieszMeasure_le_of_eq_one Λ (f := f)
      (fun x => (hχ01 (mem_range_self x)).1) hK
      (fun x hx => hχone.self_of_nhdsSet hx)).trans_lt ENNReal.ofReal_lt_top
  refine ⟨ν, inferInstance, hfinite, ?_⟩
  intro φ
  change (∫ x, j φ x ∂ν) = L φ
  rw [RealRMK.integral_rieszMeasure]
  change G (j φ) = L φ
  have hh := hG (e φ)
  change G (j φ) = L (e.symm (e φ)) at hh
  simpa only [e.symm_apply_apply] using hh

end DifferentialGeometry
