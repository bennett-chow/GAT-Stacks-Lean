/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularPartHeat

/-! # The initial energy collar on moving regular slices

In the proof of Bamler III v2, Theorem 15.28(d), the continuous initial
trace gives a small energy on a transported compact set. Its complement
costs the actual missing kernel mass. This also applies to compact sets
whose boundary has positive mass.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- Bound the energy on a single slice in terms of the oscillation on the
chosen compact core and the mass of its complement. -/
theorem regularHeat_energy_le_core_complement {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {U K : Set X} (hU : MeasurableSet U) (hK : IsCompact K)
    (v : X → ℝ) (hi : IntegrableOn (fun y => v y ^ 2) U μ) {a B : ℝ}
    (hnear : ∀ y ∈ U ∩ K, v y ^ 2 ≤ a) (hglobal : ∀ y ∈ U, v y ^ 2 ≤ B)
    (ha : 0 ≤ a) (hB : 0 ≤ B) :
    ∫ y in U, v y ^ 2 ∂μ ≤ a + B * (1 - μ.real K) := by
  let w := U.indicator (fun y => v y ^ 2)
  have hw : Integrable w μ := hi.integrable_indicator hU
  have hK' := hK.isClosed.measurableSet
  have h1 : ∫ y in K, w y ∂μ ≤ μ.real K * a := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hw.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem hK'] with y hy
    by_cases h : y ∈ U
    · simpa only [w, indicator_of_mem h] using hnear y ⟨h, hy⟩
    · simpa only [w, indicator_of_notMem h] using ha
  have h2 : ∫ y in Kᶜ, w y ∂μ ≤ μ.real Kᶜ * B := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hw.integrableOn (integrable_const _)
    exact ae_of_all _ fun y => by
      by_cases h : y ∈ U
      · simpa only [w, indicator_of_mem h] using hglobal y h
      · simpa only [w, indicator_of_notMem h] using hB
  have hmass : μ.real K ≤ 1 := by simp
  rw [← integral_indicator hU, ← integral_add_compl hK' hw]
  rw [measureReal_compl hK', probReal_univ] at h2
  calc
    _ ≤ μ.real K * a + (1 - μ.real K) * B := add_le_add h1 h2
    _ ≤ _ := by rw [mul_comm (1 - μ.real K)]; linarith only [mul_le_mul_of_nonneg_right hmass ha]

/-- On the original terminal transition, large-mass compact cores and uniform
convergence to zero on them imply decay of the total regular energy along any
time filter. Each core lives in its own actual time slice. -/
theorem regularHeat_kernel_energy_tendsto_zero_of_compact_cores {h : ℝ}
    (F : MetricFlow (Iio h)) {ι : Type*} (l : Filter ι) (s : ι → Iio h)
    (T : Iio h) (hT : ∀ i, s i ≤ T) (p : F.Slice T) (v : ∀ i, F.Slice (s i) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i y, F.HasLocalDimension ⟨s i, y⟩ 4 → (v i y) ^ 2 ≤ B)
    (hi : ∀ i, IntegrableOn (fun y => (v i y) ^ 2) {y | F.HasLocalDimension ⟨s i, y⟩ 4}
      (F.kernel (s i) T (hT i) p))
    (hcores : ∀ η > (0 : ℝ), ∀ᶠ i in l, ∃ K : Set (F.Slice (s i)), IsCompact K ∧
      1 - (F.kernel (s i) T (hT i) p).real K ≤ η ∧
      ∀ y ∈ K, F.HasLocalDimension ⟨s i, y⟩ 4 → (v i y) ^ 2 ≤ η) :
    Tendsto (fun i => ∫ y in {y | F.HasLocalDimension ⟨s i, y⟩ 4}, (v i y) ^ 2
      ∂F.kernel (s i) T (hT i) p) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (integral_nonneg fun y => sq_nonneg _)
  · intro a ha
    let η := a / (2 * (1 + B))
    have hη : 0 < η := div_pos ha (by positivity)
    filter_upwards [hcores η hη] with i hs
    obtain ⟨K, hK, hmass, hsmall⟩ := hs
    let : IsProbabilityMeasure (F.kernel (s i) T (hT i) p) :=
      (F.kernelProbability (s i) T (hT i) p).property
    have hz := regularHeat_energy_le_core_complement _ (isOpen_four_regular_slice F _).measurableSet
      hK (v i) (hi i) (fun y hy => hsmall y hy.2 hy.1) (hb i) hη.le hB
    refine hz.trans_lt ((add_le_add (le_rfl : η ≤ η)
      (mul_le_mul_of_nonneg_left hmass hB)).trans_lt ?_)
    calc
      η + B * η = a / 2 := by dsimp [η]; field_simp
      _ < a := half_lt_self ha

end RicciFlow.VolumeDichotomy
