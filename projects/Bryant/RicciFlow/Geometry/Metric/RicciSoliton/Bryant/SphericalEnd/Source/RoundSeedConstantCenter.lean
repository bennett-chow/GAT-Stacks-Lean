/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedExponentialMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGaussianMoments
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedPhysicalEntropy

/-! # The axial center in a global worldline marking is independent of time -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold DifferentialGeometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace BryantBlueprint.RoundWorldlineChart
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

def law (t : Iio (0 : ℝ)) : Measure RoundCylinder :=
  Measure.map (C.coordinates t).symm (V.conjugate.probability ⟨t, C.negative_subset t.2⟩).toMeasure

/-- Comparison of both signed exponential moments identifies centers exactly.
No temporal differentiability of the centers is required. -/
theorem center_eq {H : ℝ≥0} (hV : V.flow.IsHConcentrated H) (hI : V.times.OrdConnected)
    (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t) (a b : Iio (0 : ℝ)) (hab : a < b)
    {m n : ℝ} (ha : C.law a = roundShiftedLaw a m) (hb : C.law b = roundShiftedLaw b n) :
    m = n := by
  have hmoment (t : Iio (0 : ℝ)) (p k B : ℝ) (h : C.law t = roundShiftedLaw t p) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (k * ((C.coordinates t).symm x).2 + B))
        ∂(V.conjugate.probability ⟨t, C.negative_subset t.2⟩).toMeasure) =
        ENNReal.ofReal (Real.exp (k * p - (t : ℝ) * k ^ 2 + B)) := by
    have hm : Measurable (fun x : RoundCylinder => ENNReal.ofReal (Real.exp (k * x.2 + B))) := by
      fun_prop
    have hh := lintegral_exp_roundShiftedLaw t.2 p k B
    rw [← h] at hh
    have hm' : Measurable (fun z : V.flow.Slice ⟨t, C.negative_subset t.2⟩ =>
      (C.coordinates t).symm z) := (C.coordinates t).symm.measurable
    exact (lintegral_map hm hm').symm.trans hh
  have hc (k : ℝ) : k * m ≤ k * n := by
    have h := C.lintegral_exp_conjugate_le hV hI hl a b hab k
    have h₁ := hmoment a m k 0 ha
    simp only [add_zero] at h₁
    rw [h₁] at h
    change _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (k * ((C.coordinates b).symm y).2 +
      k ^ 2 * ((b : ℝ) - a))) ∂_ at h
    have h := h.trans_eq (hmoment b n k (k ^ 2 * ((b : ℝ) - a)) hb)
    have hh := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)
    linarith
  have h₁ := hc 1
  have h₂ := hc (-1)
  linarith

end BryantBlueprint.RoundWorldlineChart

namespace BryantBlueprint
open PhysicalSourceSlabs SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ

/-- On the original entropy-flat round seed the genuine conjugate law has the
same axial center at almost every negative time in the global synchronous coordinates. -/
theorem EntropyFlatTangent.exists_common_round_center (E : EntropyFlatTangent S (V))
    (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (V).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (V)) (hf : (V).flow.IsFutureContinuous) (C : RoundWorldlineChart (V)) :
    ∃ m : ℝ, ∀ᵐ t : ℝ, ∀ ht : t < 0, C.law ⟨t, ht⟩ = roundShiftedLaw t m := by
  have hr := D.radius_pos_of_round_seed hround e
  have hfull : D.HasFullKernelMeasure := by
    filter_upwards with s
    intro hs hneg T x hst
    apply measure_mono_null (show _ ⊆ (∅ : Set _) from ?_) (measure_empty)
    intro y hy
    exact hy (mem_iUnion.mpr (D.mem_chart_of_positive_radius _ hneg (hr _ hneg)))
  have hae : ∀ᵐ t : ℝ, ∀ ht : t < 0, ∃ m : ℝ, C.law ⟨t, ht⟩ = roundShiftedLaw t m := by
    filter_upwards [E.ae_round_gaussian_of_countable_defects B D hfull] with t hg
    intro ht
    let s : Iio (0 : ℝ) := ⟨t, ht⟩
    let θ := (C.coordinates s).symm.toEquiv
    have hθ (x y) : edist x y = cylinderSliceEDist s (θ x) (θ y) := by
      have h := C.coordinate_distance (D.isIntrinsic hf) s (θ x) (θ y)
      have hx : C.coordinates s (θ x) = x := (C.coordinates s).apply_symm_apply x
      have hy : C.coordinates s (θ y) = y := (C.coordinates s).apply_symm_apply y
      exact (congrArg₂ edist hx hy).symm.trans h
    have hcov := D.roundChartImage_iUnion_eq_univ ht θ (fun x => hr _ ht)
    obtain ⟨m, hm⟩ := hg ht θ hθ (by rw [hcov, compl_univ]; exact countable_empty)
    have hμ := congrArg (fun ν => nativeBorelMeasure (X := RoundCylinder) ν) hm
    have hθm : Measurable θ := (C.coordinates s).symm.measurable
    have hμ' := (nativeBorelMeasure_map
      ((V).conjugate.probability ⟨t, mem_Iic.mpr ht.le⟩).toMeasure θ hθm).symm.trans hμ
    rw [nativeBorelMeasure_withDensity] at hμ'
    have : IsProbabilityMeasure (C.law s) := (Measure.isProbabilityMeasure_map_iff
      (C.coordinates s).symm.measurable.aemeasurable).mpr
        ((V).conjugate.probability ⟨s, C.negative_subset s.2⟩).property
    exact ⟨m, (round_gaussian_volume_normalization s _ m (C.law s) hμ').2⟩
  have hpos : volume (Ioo (-2 : ℝ) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨r, hrI, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hae)
  have hr₀ : r < 0 := hrI.2.trans (by norm_num)
  obtain ⟨m, hm⟩ := hg hr₀
  refine ⟨m, ?_⟩
  filter_upwards [hae] with t ht'
  intro ht
  obtain ⟨m', hm'⟩ := ht' ht
  have hh := @RoundWorldlineChart.center_eq _ C _ (D.setting.hConcentrated none)
    (D.ordConnected none) (D.setting.leftOpen none)
  rcases lt_trichotomy t r with h | h | h
  · exact (hh ⟨t, ht⟩ ⟨r, hr₀⟩ h hm' hm) ▸ hm'
  · subst t
    exact hm
  · exact (hh ⟨r, hr₀⟩ ⟨t, ht⟩ h hm hm').symm ▸ hm'

end BryantBlueprint
