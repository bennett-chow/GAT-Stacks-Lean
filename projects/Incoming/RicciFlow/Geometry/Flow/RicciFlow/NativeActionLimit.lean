/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKilledAction

/-! # Limits of nonnegative action under varying measures -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- An integrable majorant for the spatial integrals. This also records spatial
integrability, without requiring measurability of the masses as functions of time. -/
def nativeActionBound (ν : Measure Y) (μ : Y → Measure X) (F : Y → X → ℝ) (B : ℝ) : Prop :=
  ∃ w : Y → ℝ, Integrable w ν ∧ (∫ t, w t ∂ν) ≤ B ∧
    ∀ᵐ t ∂ν, Integrable (F t) (μ t) ∧ (∀ᵐ x ∂μ t, 0 ≤ F t x) ∧ (∫ x, F t x ∂μ t) ≤ w t

/-- Stability under almost-everywhere convergence on almost every time slice. -/
def nativeActionLimitContract (ν : Measure Y) (μ : Y → Measure X) : Prop :=
  ∀ (F : ℕ → Y → X → ℝ) (f : Y → X → ℝ) (B : ℝ),
    (∀ j, nativeActionBound ν μ (F j) B) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂μ t, Tendsto (fun j => F j t x) atTop (𝓝 (f t x))) →
    nativeActionBound ν μ f B

open scoped ENNReal
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private lemma mass_limit (μ : Measure X) (F : ℕ → X → ℝ) (f : X → ℝ) (u : ℕ → ℝ)
    (hi : ∀ j, Integrable (F j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ F j x) ∧ (∫ x, F j x ∂μ) ≤ u j)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hl : liminf (fun j => ENNReal.ofReal (u j)) atTop < ⊤) :
    Integrable f μ ∧ (∀ᵐ x ∂μ, 0 ≤ f x) ∧
      (∫ x, f x ∂μ) ≤ (liminf (fun j => ENNReal.ofReal (u j)) atTop).toReal := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [ht, ae_all_iff.mpr (fun j => (hi j).2.1)] with x hx hp
    exact ge_of_tendsto' hx hp
  have hm := aestronglyMeasurable_of_tendsto_ae (f := F) atTop (fun j => (hi j).1.1) ht
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ liminf (fun j => ENNReal.ofReal (u j)) atTop := by
    have h₁ := lintegral_liminf_le' (u := (atTop : Filter ℕ))
      (fun j => (hi j).1.1.aemeasurable.ennreal_ofReal)
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h₁.trans (liminf_le_liminf ?_))
    · filter_upwards [ht] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    filter_upwards [] with j
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j).1 (hi j).2.1]
    exact ENNReal.ofReal_le_ofReal (hi j).2.2
  have hfi : Integrable f μ := ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt hl)⟩
  refine ⟨hfi, hn, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact ENNReal.toReal_mono hl.ne h

/-- Take the lower limit of the time majorants in the extended nonnegative reals.
It is finite at almost every clock. Spatial Fatou at those clocks suffices. -/
theorem native_action_limit (ν : Measure Y) (μ : Y → Measure X) :
    nativeActionLimitContract ν μ := by
  intro F f B hF ht
  choose w hi hb hw using hF
  have hn (j) : ∀ᵐ t ∂ν, 0 ≤ w j t :=
    (hw j).mono fun _ h => (integral_nonneg_of_ae h.2.1).trans h.2.2
  let L := fun t => liminf (fun j => ENNReal.ofReal (w j t)) atTop
  have hm : AEMeasurable L ν :=
    AEMeasurable.liminf fun j => (hi j).1.aemeasurable.ennreal_ofReal
  obtain ⟨hfin, hbound⟩ := time_fatou ν w hi hn (tendsto_const_nhds (x := B)) hb
  have hp : 0 ≤ B := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  refine ⟨fun t => (L t).toReal, ?_, ?_, ?_⟩
  · refine ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      lintegral_congr_ae (ofReal_toReal_ae_eq hfin)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_toReal hm hfin, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  filter_upwards [ht, hfin, ae_all_iff.mpr hw] with t ht' hl h
  exact mass_limit (μ t) (fun j => F j t) (f t) (fun j => w j t) h ht' hl

end DifferentialGeometry.PDE.RicciFlow
end
