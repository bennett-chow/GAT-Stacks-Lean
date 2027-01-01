/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelEntropyTruncation

/-! # A single positive-mass comparison controls the global second moment -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Convergence of the mass and signed moment on one positive-mass set,
together with a uniform variance bound, controls the global second moments. -/
theorem potential_square_bounded_of_compact_observations {X : Type*} [MeasurableSpace X]
    (m : ℕ → Measure X) (f : ℕ → X → ℝ) (U : ℕ → Set X) (meas : ∀ i, MeasurableSet (U i))
    {q₀ j₀ V : ℝ} (hpos : 0 < q₀)
    (bounds : ∀ᶠ i in atTop, IsProbabilityMeasure (m i) ∧ MemLp (f i) 2 (m i) ∧
      variance (f i) (m i) ≤ V)
    (mass : Tendsto (fun i => (m i).real (U i)) atTop (𝓝 q₀))
    (signed : Tendsto (fun i => ∫ y in U i, f i y ∂m i) atTop (𝓝 j₀)) :
    ∃ B : ℝ, ∀ᶠ i in atTop, (∫ y, (f i y) ^ 2 ∂m i) ≤ B := by
  let q i := (m i).real (U i)
  let j i := ∫ y in U i, f i y ∂m i
  let e (a b : ℝ) := |b / a| + Real.sqrt ((1 - a) / a * V)
  have he : Tendsto (fun i => e (q i) (j i)) atTop (𝓝 (e q₀ j₀)) :=
    (signed.div mass hpos.ne').abs.add (Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_const_nhds.sub mass).div mass hpos.ne').mul_const V))
  let M := e q₀ j₀ + 1
  refine ⟨V + M ^ 2, ?_⟩
  filter_upwards [bounds, mass.eventually (Ioi_mem_nhds hpos),
    he.eventually (Iio_mem_nhds (lt_add_one (e q₀ j₀)))] with i hi hqi hei
  obtain ⟨prob, square, hv⟩ := hi
  let : IsProbabilityMeasure (m i) := prob
  have hle : q i ≤ 1 := (measureReal_mono (subset_univ (U i))).trans_eq probReal_univ
  have err : |j i / q i - ∫ y, f i y ∂m i| ≤ Real.sqrt ((1 - q i) / q i * V) :=
    (abs_setIntegral_div_sub_integral_le_sqrt_variance square (meas i) hqi).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (div_nonneg (sub_nonneg.mpr hle) hqi.le)))
  let mean := ∫ y, f i y ∂m i
  have hmean : |mean| ≤ M := calc
    |mean| = |j i / q i + (mean - j i / q i)| := by congr 1; ring
    _ ≤ |j i / q i| + |mean - j i / q i| := abs_add_le _ _
    _ ≤ e (q i) (j i) := add_le_add le_rfl ((abs_sub_comm mean (j i / q i)).le.trans err)
    _ ≤ M := hei.le
  have hsquare := variance_eq_sub square
  change variance (f i) (m i) = (∫ y, (f i y) ^ 2 ∂m i) - mean ^ 2 at hsquare
  change variance (f i) (m i) ≤ V at hv
  change (∫ y, (f i y) ^ 2 ∂m i) ≤ V + M ^ 2
  have squareMean : mean ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs mean]
    exact pow_le_pow_left₀ (abs_nonneg _) hmean _
  linarith only [hsquare, hv, squareMean]

end RicciFlow.VolumeDichotomy
