/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import GaugeRatio

/-! # Rescaling a local chart density

The chart law may be stated with an arbitrary real function. Only the
positive rescaling factor needs to be measurable on the chart target.
-/

noncomputable section
open Set Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck

open private map_weight from ChartDensity

/-- For the first inequality take a measurable minorant representing the
original measure. For the reverse inequality do the same for the product
and divide the minorant by the positive finite weight. -/
private theorem gauge_with_density {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] (f : α → ℝ≥0∞) {w : α → ℝ≥0∞} (hw : AEMeasurable w ν)
    (hz : ∀ x, w x ≠ 0) (ht : ∀ x, w x ≠ ⊤) :
    (ν.withDensity f).withDensity w = ν.withDensity (w * f) := by
  apply le_antisymm
  · obtain ⟨a, ha, hle, he⟩ := exists_measurable_le_withDensity_eq ν f
    rw [← he, ← withDensity_mul₀ ha.aemeasurable hw, mul_comm a w]
    exact withDensity_mono (ae_of_all _ fun x => mul_le_mul_right (hle x) (w x))
  obtain ⟨a, ha, hle, he⟩ := exists_measurable_le_withDensity_eq ν (w * f)
  have hmul : w⁻¹ * a * w = a := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, mul_right_comm,
      ENNReal.inv_mul_cancel (hz x) (ht x), one_mul]
  have hm : ν.withDensity (w⁻¹ * a) ≤ ν.withDensity f := by
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    calc
      (w x)⁻¹ * a x ≤ (w x)⁻¹ * (w x * f x) := mul_le_mul_right (hle x) _
      _ = f x := by rw [← mul_assoc, ENNReal.inv_mul_cancel (hz x) (ht x), one_mul]
  have heq : ν.withDensity a = (ν.withDensity (w⁻¹ * a)).withDensity w := by
    rw [← withDensity_mul₀ (hw.inv.mul ha.aemeasurable) hw, hmul]
  rw [← he, heq]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono_measure hm s) le_rfl

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Push the weighted measure through the same chart, restricted to its
source. The inverse chart evaluates the weight on the target. -/
theorem gauge_volume_germ {μ : Measure V} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {v : V} {D : F → ℝ} (h : HasVolumeGerm μ E v D) {b : V → ℝ} (hb : Continuous b) :
    HasVolumeGerm (gaugeVolume μ b) E v
      (fun z => Real.exp (b ((chartAt F v).symm z) / 2) * D z) := by
  obtain ⟨s, hs, hv, he⟩ := h
  refine ⟨s, hs, hv, ?_⟩
  let c := chartAt F v
  let ν := (complexRealBasis (E := F) E).addHaar.restrict c.target
  let W := fun x => Real.exp (b x / 2)
  have hW : Continuous W := Real.continuous_exp.comp (hb.div_const 2)
  let w := fun z => ENNReal.ofReal (W (c.symm z))
  have hw : AEMeasurable w ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hW.comp_continuousOn c.symm.continuousOn).aemeasurable c.open_target.measurableSet)
  have hz (z : F) : w z ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  unfold gaugeVolume
  rw [map_weight μ c W hW, restrict_withDensity hs.measurableSet, he,
    restrict_withDensity hs.measurableSet, restrict_withDensity hs.measurableSet]
  rw [gauge_with_density (ν := ν.restrict s) (fun z => ENNReal.ofReal (D z))
    hw.restrict hz (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end MMPCheck
end
