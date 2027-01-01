/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-! # Chart flux controlled by the actual regular spacetime packing

The integrated pairing is taken in an open subset of a prescribed regular
chart. Its nonzero set is open. This permits the packing bound even if the
larger shell is nonmeasurable or has positive boundary volume.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open Bamler Bamler.MetricFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcomp : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Native packing controls the ordinary volume of an open part of the
exact chart domain on which a heat test is evaluated. -/
theorem closedRegularChart_open_volume_le_packing (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (W : Opens φ.Carrier) {U : Set W} (hU : IsOpen U)
    (S : Set F.regularPart) (contained : ∀ x ∈ U, φ.toRegularPartChart (x.val, ⟨t, ht⟩) ∈ S) :
    regularChartOpenVolume φ t W U ≤ (F.regularPartSpacetime hI hIn hcomp).sliceVolume t S := by
  let _ : BorelSpace φ.Carrier := ⟨rfl⟩
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) W.isOpen)
  have image := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    ((φ.metric t).restrictOpen W) (φ.metric t) Subtype.val (isLocalDiffeomorph_subtype_val W)
    Subtype.val_injective (fun x v w => by
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
      exact SmoothRiemannianMetric.restrictOpen_inner (φ.metric t) W x v w) hU.measurableSet
  change riemannianVolumeMeasure (𝓡 φ.dim) W ((φ.metric t).restrictOpen W) U ≤ _
  rw [image]
  apply (F.regularPartSpacetime hI hIn hcomp).le_sliceVolume (φ := φ.toRegularPartChart)
    ⟨φ, rfl⟩ ht (W.isOpen.isOpenMap_subtype_val U hU)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, rfl⟩
  exact contained x hx

/-- A pointwise bound on a continuous cutoff flux gives the extended-real
estimate used by time-integrated packing. No measurability or finiteness
assumption on the supplied shell enters this inequality. -/
theorem closedRegularChart_flux_enorm_le_packing (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (W : Opens φ.Carrier) (f : W → ℝ) (hf : Continuous f)
    (S : Set F.regularPart)
    (contained : ∀ x ∈ support f, φ.toRegularPartChart (x.val, ⟨t, ht⟩) ∈ S)
    (C : ℝ) (bound : ∀ x ∈ support f, |f x| ≤ C) :
    ‖∫ x, f x ∂regularChartOpenVolume φ t W‖ₑ ≤
      ENNReal.ofReal C * (F.regularPartSpacetime hI hIn hcomp).sliceVolume t S := by
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  let μ := regularChartOpenVolume φ t W
  have vol := closedRegularChart_open_volume_le_packing hI hIn hcomp φ ht W
    hf.isOpen_support S contained
  rw [← MeasureTheory.setIntegral_support (F := f)]
  calc
    ‖∫ x in support f, f x ∂μ‖ₑ ≤ ∫⁻ x in support f, ‖f x‖ₑ ∂μ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ _ in support f, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hf.isOpen_support.measurableSet] with x hx
      exact (Real.enorm_eq_ofReal_abs _).le.trans (ENNReal.ofReal_le_ofReal (bound x hx))
    _ = ENNReal.ofReal C * μ (support f) := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_right vol _

end RicciFlow.VolumeDichotomy
