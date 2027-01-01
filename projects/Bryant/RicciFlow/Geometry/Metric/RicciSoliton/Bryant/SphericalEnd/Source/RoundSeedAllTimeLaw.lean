/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedConjugateTestContinuity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TestConvergence

/-! # The fixed-center native Gaussian law at every negative time -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold Bamler
open Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

instance roundShiftedLaw_isProbabilityMeasure (t m : ℝ) :
    IsProbabilityMeasure (roundShiftedLaw t m) := by
  let A := (volume : Measure (Euc 4)).toSphere
  let : NeZero A := ⟨Measure.toSphere_ne_zero _⟩
  exact inferInstanceAs (IsProbabilityMeasure (((A univ)⁻¹ • A).prod _))

namespace RoundWorldlineChart
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- Joint test continuity removes the exceptional times without choosing any new axial marking. -/
theorem law_eq_all_of_ae {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    {m : ℝ} (h : ∀ᵐ r : ℝ, ∀ hr : r < 0, C.law ⟨r, hr⟩ = roundShiftedLaw r m)
    (t : Iio (0 : ℝ)) : C.law t = roundShiftedLaw t m := by
  let b := (t : ℝ) / 2
  have hneg : (t : ℝ) < 0 := t.2
  have htb : (t : ℝ) < b := by dsimp [b]; linarith
  have hb₀ : b < 0 := by dsimp [b]; linarith
  let G := {r : ℝ | ∃ hr : r ∈ Ioo (t : ℝ) b,
    C.law ⟨r, hr.2.trans hb₀⟩ = roundShiftedLaw r m}
  have hd : (t : ℝ) ∈ closure G := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hεt : (t : ℝ) < min b ((t : ℝ) + ε) := lt_min htb (lt_add_of_pos_right _ hε)
    have hmass : volume (Ioo (t : ℝ) (min b ((t : ℝ) + ε))) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hεt)
    obtain ⟨r, hr, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass (ae_restrict_of_ae h)
    have hrb : r < b := hr.2.trans_le (min_le_left _ _)
    refine ⟨r, ⟨⟨hr.1, hrb⟩, hg (hrb.trans hb₀)⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1.le), neg_sub]
    linarith only [hr.2.trans_le (min_le_right _ _)]
  obtain ⟨r, hr, hrt⟩ := mem_closure_iff_seq_limit.mp hd
  choose hw hgood using hr
  let u (n : ℕ) : Iio (0 : ℝ) := ⟨r n, (hw n).2.trans hb₀⟩
  have hu : Tendsto u atTop (𝓝 t) := tendsto_subtype_rng.mpr hrt
  let ν : ProbabilityMeasure RoundCylinder := ⟨C.law t, (Measure.isProbabilityMeasure_map_iff
    (C.coordinates t).symm.measurable.aemeasurable).mpr
      (V.conjugate.probability ⟨t, C.negative_subset t.2⟩).property⟩
  let q (r : ℝ) : ProbabilityMeasure RoundCylinder := ⟨roundShiftedLaw r m, inferInstance⟩
  have h₁ : Tendsto (fun n => q (r n)) atTop (𝓝 ν) := by
    apply SphericalEnd.tendsto_probabilityMeasure_of_contMDiff_tests Cyl
    intro f hf hc _
    obtain ⟨L, _, hL⟩ := C.conjugate_test_slope hV hI hl htb hb₀ hf hc
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (g := fun n => L * (r n - t))
    · intro n
      have hs := hL t (u n) ⟨le_rfl, htb.le⟩ ⟨(hw n).1.le, (hw n).2.le⟩
      rw [dist_comm, Real.dist_eq]
      change |(∫ x, f x ∂C.law t) - ∫ x, f x ∂roundShiftedLaw (r n) m| ≤ _
      exact (hgood n) ▸ hs
    · simpa using (tendsto_const_nhds (x := L)).mul (hrt.sub (tendsto_const_nhds (x := (t : ℝ))))
  have h₂ : Tendsto (fun n => q (r n)) atTop (𝓝 (q t)) := by
    apply SphericalEnd.tendsto_probabilityMeasure_of_contMDiff_tests Cyl
    intro f hf hc _
    exact ((continuous_integral_roundShiftedLaw m hf.continuous hc).continuousAt.tendsto.comp hu)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ h₂)

end RoundWorldlineChart
end BryantBlueprint
