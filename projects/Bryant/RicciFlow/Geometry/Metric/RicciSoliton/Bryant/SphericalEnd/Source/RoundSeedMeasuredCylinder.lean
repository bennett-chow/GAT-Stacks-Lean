/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedAllTimeLaw

/-! # A smooth measured shrinking cylinder on the original round tangent representative -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold DifferentialGeometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace BryantBlueprint
open PhysicalSourceSlabs SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ

/-- On the physical future-continuous representative of the round metric tangent, the
same smooth worldline coordinates identify distance, minimal transition kernels and
all distinguished measures with the normalized shrinking cylinder. -/
theorem EntropyFlatTangent.isRoundShrinkingCylinder_of_radiusAtlas (E : EntropyFlatTangent S (V))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (V).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (V)) (hf : (V).flow.IsFutureContinuous) : IsRoundShrinkingCylinder (V) := by
  have hmeas := E.ae_round_slice_native_law_of_positive_radius B D hround e
    (D.radius_pos_of_round_seed hround e)
  have hvol : volume (Ioo (-2 : ℝ) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨T, hT, hθ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae hmeas)
  have hT₀ : T < 0 := hT.2.trans (by norm_num)
  obtain ⟨θ, hd, hm⟩ := hθ hT₀
  obtain ⟨φ, hdim, hJ, honto⟩ := D.exists_global_round_chart hround e hf
  obtain ⟨C, hC⟩ := exists_roundWorldlineChart_with_marking hround e φ hdim hJ honto hT₀
    θ.toEquiv hd
  let s : Iio (0 : ℝ) := ⟨T, hT₀⟩
  have hs : C.law s = cylinderConjugate T := by
    have he : (fun y => (C.coordinates s).symm y) = θ := by
      funext y
      obtain ⟨x, rfl⟩ := C.onto (C.negTime s) y
      change C.coord ((C.sliceHomeomorph s).symm ((C.sliceHomeomorph s) x)) = _
      rw [Homeomorph.symm_apply_apply]
      exact hC x
    exact (congrArg (fun f => Measure.map f ((V).conjugate.probability
      ⟨T, mem_Iic.mpr hT₀.le⟩).toMeasure) he).trans hm
  obtain ⟨m, hα⟩ := E.exists_common_round_center B D hround e hf C
  have hall := C.law_eq_all_of_ae (D.setting.hConcentrated none) (D.ordConnected none)
    (D.setting.leftOpen none) hα
  have heq : roundShiftedLaw T m = roundShiftedLaw T 0 := (hall s).symm.trans hs
  have hzero : m = 0 := by
    have ha := lintegral_exp_roundShiftedLaw hT₀ m 1 0
    rw [heq, lintegral_exp_roundShiftedLaw hT₀ 0 1 0] at ha
    have hh := Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
      (Real.exp_pos _).le).mp ha)
    linarith
  subst m
  refine ⟨C.negative_subset, C.coordinates, C.geometricPresentation (D.setting.hConcentrated none)
    (D.ordConnected none) (D.setting.leftOpen none) (D.isIntrinsic hf), ?_⟩
  intro t
  have h := congrArg (Measure.map (C.coordinates t)) (hall t).symm
  change Measure.map (C.coordinates t) (cylinderConjugate t) =
    Measure.map (C.coordinates t) (Measure.map (C.coordinates t).symm _) at h
  let ρ := ((V).conjugate.probability ⟨t, C.negative_subset t.2⟩).toMeasure
  have hmap : Measure.map (C.coordinates t) (Measure.map (C.coordinates t).symm ρ) =
      Measure.map (id : (V).flow.Slice ⟨t, C.negative_subset t.2⟩ → _) ρ := by
    exact (Measure.map_map (C.coordinates t).measurable (C.coordinates t).symm.measurable).trans
      (congrArg (fun f => Measure.map f ρ) (funext (C.coordinates t).apply_symm_apply))
  exact h.trans (hmap.trans (Measure.map_id (μ := ρ)))

/-- A physical entropy-flat round metric seed admits a terminal-time-preserving,
a.e.-isometric tangent representative with the complete measured round model structure.
The original closed approximations supply regularity and the cylinder heat presentation. -/
theorem EntropyFlatTangent.exists_measured_round_representative
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : EntropyFlatTangent S Q)
    (hround : HasRoundThreeCylinderSlices Q) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous ∧
      IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ) := by
  obtain ⟨F, μ, e, he, hf, _, E', _, B, p, D, _⟩ := E.exists_full_kernel_measure_radiusAtlas
  exact ⟨F, μ, e, he, hf, E'.isRoundShrinkingCylinder_of_radiusAtlas B D hround e hf⟩

end BryantBlueprint
