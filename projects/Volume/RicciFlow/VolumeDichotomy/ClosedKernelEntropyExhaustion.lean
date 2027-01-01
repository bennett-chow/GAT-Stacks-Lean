/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelEntropyTruncation

/-! # Passing pointed entropy through a fixed-domain exhaustion

Each comparison domain is tested along the original sequence before the
domain is enlarged. The variance estimate controls the untested mass.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Convergence of the masses and signed integrals on each fixed comparison
domain determines the full mean on the entire original sequence. The
limiting domain masses tend to one and the potentials have bounded variance. -/
theorem closedKernel_integral_of_exhausting_comparisons
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ) (C : ℕ → ∀ i, Set (X i)) (hC : ∀ k i, MeasurableSet (C k i))
    (hf : ∀ᶠ i in atTop, MemLp (f i) 2 (μ i)) {B L : ℝ}
    (hb : ∀ᶠ i in atTop, variance (f i) (μ i) ≤ B)
    (m J : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 1)) (hJ : Tendsto J atTop (𝓝 L))
    (hmC : ∀ k, Tendsto (fun i => (μ i).real (C k i)) atTop (𝓝 (m k)))
    (hJC : ∀ k, Tendsto (fun i => ∫ x in C k i, f i x ∂μ i) atTop (𝓝 (J k))) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 L) := by
  let a i := ∫ x, f i x ∂μ i
  let e (q u : ℝ) := |u / q - L| + Real.sqrt ((1-q) / q * B)
  have he {l : Filter ℕ} {q j : ℕ → ℝ} {q₀ j₀ : ℝ}
      (hq : Tendsto q l (𝓝 q₀)) (hj : Tendsto j l (𝓝 j₀)) (hpos : q₀ ≠ 0) :
      Tendsto (fun i => e (q i) (j i)) l (𝓝 (e q₀ j₀)) := by
    apply Tendsto.add
    · exact ((hj.div hq hpos).sub_const L).abs
    · exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (((tendsto_const_nhds.sub hq).div hq hpos).mul_const B)
  have he0 : e 1 L = 0 := by simp [e]
  have small := he hm hJ one_ne_zero
  rw [he0] at small
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hkpos,hkε⟩ := (hm.eventually (Ioi_mem_nhds zero_lt_one) |>.and
    (small.eventually (Iio_mem_nhds hε))).exists
  let q i := (μ i).real (C k i)
  let j i := ∫ x in C k i, f i x ∂μ i
  have hk : Tendsto (fun i => e (q i) (j i)) atTop (𝓝 (e (m k) (J k))) :=
    he (hmC k) (hJC k) hkpos.ne'
  filter_upwards [hf,hb,(hmC k).eventually (Ioi_mem_nhds hkpos),
    hk.eventually (Iio_mem_nhds hkε)] with i hi hB hi0 hiε
  have hle : q i ≤ 1 := (measureReal_mono (subset_univ (C k i))).trans_eq probReal_univ
  have hv : |j i / q i - a i| ≤ Real.sqrt ((1-q i) / q i * B) :=
    (abs_setIntegral_div_sub_integral_le_sqrt_variance hi (hC k i) hi0).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB (div_nonneg (sub_nonneg.mpr hle) hi0.le)))
  change dist (a i) L < ε
  calc
    dist (a i) L ≤ dist (a i) (j i / q i) + dist (j i / q i) L := dist_triangle _ _ _
    _ ≤ e (q i) (j i) := by
      rw [dist_comm (a i), Real.dist_eq, Real.dist_eq]
      dsimp only [e]
      linarith only [hv]
    _ < ε := hiε

end RicciFlow.VolumeDichotomy
