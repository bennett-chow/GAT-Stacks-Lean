/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedExponentialHeat

/-! # Exponential moments of the actual cylindrical transition laws -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold DifferentialGeometry Bamler ProbabilityTheory
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- The genuine backward transition law carries no more than the exact exponential
moment of the Gaussian displacement on the line. This estimate applies to every pole. -/
theorem lintegral_exp_kernel_le {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (a b : Iio (0 : ℝ)) (hab : a < b) (k : ℝ) (x : RoundCylinder) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (k * ((C.coordinates a).symm y).2))
      ∂((V.flow.restrict C.negative_subset).kernel a b hab.le) (C.coordinates b x)) ≤
      ENNReal.ofReal (roundExpWave k a b x) := by
  classical
  obtain ⟨χ, hsm, hc, hB, hlim⟩ := exists_round_cutoffs
  let η := ((V.flow.restrict C.negative_subset).kernel a b hab.le) (C.coordinates b x)
  let : IsProbabilityMeasure η := ((V.flow.restrict C.negative_subset).kernelProbability
    a b hab.le (C.coordinates b x)).property
  let f (n : ℕ) (p : RoundCylinder) := χ n p * Real.exp (k * p.2)
  have hfs (n : ℕ) : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ (f n) := (hsm n).mul
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_snd))
  have hfc (n : ℕ) : HasCompactSupport (f n) := (hc n).mul_right
  have hfn (n p) : 0 ≤ f n p := mul_nonneg (hB n p).1 (Real.exp_pos _).le
  let F (n : ℕ) (y : (V.flow.restrict C.negative_subset).Slice a) :=
    ENNReal.ofReal (f n ((C.coordinates a).symm y))
  have hm (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp ((hfs n).continuous.measurable.comp
      (C.coordinates a).symm.measurable)
  have he (y : (V.flow.restrict C.negative_subset).Slice a) :
      liminf (fun n => F n y) atTop =
        ENNReal.ofReal (Real.exp (k * ((C.coordinates a).symm y).2)) := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim ((C.coordinates a).symm y)] with n hn
    simp [F, f, hn]
  calc
    _ = ∫⁻ y, liminf (fun n => F n y) atTop ∂η := lintegral_congr fun y => (he y).symm
    _ ≤ _ := lintegral_liminf_le hm
    _ ≤ ENNReal.ofReal (roundExpWave k a b x) := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      apply Eventually.of_forall
      intro n
      have hv := roundExpWave_solves k a b b.2
      have hh := C.heat_le_of_initial_le hV hI hl a b hab (hfs n) (hfc n) hv
        (fun _ _ _ => (Real.exp_pos _).le)
        (fun y => mul_le_of_le_one_left (Real.exp_pos _).le (hB n y).2) b
          (right_mem_Icc.mpr hab.le) x
      obtain ⟨M, hM⟩ := (hfc n).exists_bound_of_continuous (hfs n).continuous
      have hi : Integrable (fun y => f n ((C.coordinates a).symm y)) η :=
        Integrable.of_bound ((hfs n).continuous.measurable.comp
          (C.coordinates a).symm.measurable).aestronglyMeasurable M
            (Eventually.of_forall fun _ => hM _)
      change ∫⁻ y, ENNReal.ofReal (f n ((C.coordinates a).symm y)) ∂η ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => hfn n _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [kernelEvolutionIn, dite_eq_left (show (b : ℝ) ∈ Iio 0 ∧ (a : ℝ) ≤ b
        from ⟨b.2, hab.le⟩)] using hh

/-- The distinguished law inherits the exponential comparison by the actual conjugate
measure reproduction identity. -/
theorem lintegral_exp_conjugate_le {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (a b : Iio (0 : ℝ)) (hab : a < b) (k : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (k * ((C.coordinates a).symm y).2))
      ∂(V.conjugate.probability ⟨a, C.negative_subset a.2⟩).toMeasure) ≤
    ∫⁻ y, ENNReal.ofReal (roundExpWave k a b ((C.coordinates b).symm y))
      ∂(V.conjugate.probability ⟨b, C.negative_subset b.2⟩).toMeasure := by
  let A : V.times := ⟨a, C.negative_subset a.2⟩
  let B : V.times := ⟨b, C.negative_subset b.2⟩
  let f : V.flow.Slice A → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (k * ((C.coordinates a).symm y).2))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (C.coordinates a).symm.measurable.snd))
  change (∫⁻ y, f y ∂(V.conjugate.probability A).toMeasure) ≤ _
  rw [V.conjugate.reproduction A B hab.le]
  refine (Measure.lintegral_bind (V.flow.kernel A B hab.le).aemeasurable
    hm.aemeasurable).trans_le ?_
  apply lintegral_mono
  intro y
  obtain ⟨x, rfl⟩ := (C.coordinates b).surjective y
  dsimp only
  rw [(C.coordinates b).symm_apply_apply x]
  exact C.lintegral_exp_kernel_le hV hI hl a b hab k x

end BryantBlueprint.RoundWorldlineChart
