/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDefectLimit
import OriginalSublevelContractionsSources

/-! # Limit of the pairing from the compact source -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The level identities need only hold from zero to almost every
proper endpoint. No convergence of the values at the final time is imposed. -/
def nativePairingPrimitiveLimitContract : Prop :=
  ∀ (T : ℝ), 0 < T →
    let ν := volume.restrict (Ioo 0 T)
    ∀ (Y Q : ℕ → ℝ → ℝ) (y q : ℝ → ℝ) (y₀ : ℝ),
      (∀ j, ∀ᵐ b ∂ν, IntegrableOn (Q j) (Ioo 0 b) ∧
        Y j b - Y j 0 = ∫ t in Ioo 0 b, Q j t) →
      Tendsto (fun j => Y j 0) atTop (𝓝 y₀) → Integrable q ν →
      nativePairingDefect ν (fun j b => Q j b - q b) →
      nativePairingDefect ν (fun j b => Y j b - y b) →
      let C := fun b => y₀ + ∫ t in Ioo 0 b, q t
      C 0 = y₀ ∧ AbsolutelyContinuousOnInterval C 0 T ∧
      (∀ᵐ b ∂ν, HasDerivAt C (q b) b) ∧
      (∀ᵐ b ∂ν, Tendsto (fun j => Y j b) atTop (𝓝 (C b))) ∧ y =ᵐ[ν] C

open private ac_primitive from RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

private lemma smaller_defect {μ ν : Measure ℝ} (hle : μ ≤ ν) {A : ℕ → ℝ → ℝ}
    (h : nativePairingDefect ν A) : nativePairingDefect μ A := by
  obtain ⟨w, B, hw, he⟩ := h
  refine ⟨w, B, fun j => ⟨(hw j).1.mono_measure hle, ae_mono hle (hw j).2.1,
    (integral_mono_measure hle (hw j).2.1 (hw j).1).trans (hw j).2.2⟩, ?_⟩
  intro δ hd
  obtain ⟨⟨W, hW, hb⟩, ht⟩ := he δ hd
  exact ⟨⟨W, hW.mono_measure hle, fun j => ae_mono hle (hb j)⟩, ae_mono hle ht⟩

/-- First pass the integral on each common good prefix. Then identify the
values with the prescribed pairing by the separate defect in those values. -/
theorem native_pairing_primitive_limit : nativePairingPrimitiveLimitContract := by
  intro T hT ν Y Q y q y₀ hp h0 hi hQ hY C
  have hl : ∀ᵐ b ∂ν, Tendsto (fun j => Y j b) atTop (𝓝 (C b)) := by
    filter_upwards [ae_all_iff.mpr hp, ae_restrict_mem measurableSet_Ioo] with b hb ht
    let μ := volume.restrict (Ioo 0 b)
    have hle : μ ≤ ν := Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
    have hq := hi.mono_measure hle
    have hj (j) : Integrable (Q j) μ := (hb j).1
    have hh := ((native_defect_limit μ _ (smaller_defect hle hQ)).1
      (fun j => ((hj j).sub hq).aestronglyMeasurable)).2
    have hL : Tendsto (fun j => ∫ t, Q j t ∂μ) atTop (𝓝 (∫ t, q t ∂μ)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hh
      rw [← integral_sub (hj j) hq]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (fun t => Q j t - q t)
    refine (h0.add hL).congr' (Eventually.of_forall fun j => ?_)
    change Y j 0 + (∫ t in Ioo 0 b, Q j t) = Y j b
    rw [← (hb j).2, add_sub_cancel]
  have hac : Integrable q (volume.restrict (Icc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hi
  have eq (b : ℝ) (hb : b ∈ Icc 0 T) : C b = y₀ + ∫ t in (0 : ℝ)..b, q t := by
    rw [intervalIntegral.integral_of_le hb.1, ← restrict_Ioo_eq_restrict_Ioc]
  refine ⟨by simp [C], ?_, ?_, hl, ?_⟩
  · apply (ac_primitive hT.le hac y₀).congr
    rw [uIcc_of_le hT.le]
    exact fun b hb => (eq b hb).symm
  · have hI : IntervalIntegrable q volume 0 T := by
      rw [intervalIntegrable_iff', uIcc_of_le hT.le]
      exact hac
    filter_upwards [ae_restrict_of_ae hI.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with b hb ht
    rw [uIcc_of_le hT.le] at hb
    have hh := (hasDerivAt_const b y₀).add (hb (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, hT.le⟩)
    rw [zero_add] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr using eq r hr
  have hz := (native_defect_limit ν _ hY).2 (fun b => C b - y b)
    (hl.mono fun b h => h.sub_const (y b))
  exact hz.mono fun _ h => (sub_eq_zero.mp h).symm

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_pairing_primitive_limit))

end DifferentialGeometry.PDE.RicciFlow
end
