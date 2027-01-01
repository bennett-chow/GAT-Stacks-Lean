/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.ConditionalMean
import RicciFlow.Bamler.Entropy.PointedEnergyBounds

/-! # Pointed Nash entropy from sets carrying almost all the physical kernel mass

Bamler I, Proposition `Prop_NN_more_basic`, equation `eq_fNNn_sq`, bounds the
variance of the normalized logarithmic potential. This supplies a truncation
estimate for the compact-set limit argument in Bamler III, Theorem `Thm_NN_in_limit` (a).
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- If measurable test domains capture asymptotically full mass, the limit of the
integrals on those domains is the limit of the full integrals. Only a uniform
variance bound is needed. Both the measure and its carrier may vary. -/
theorem closedKernel_integral_of_high_mass_domains {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ) (C : ∀ i, Set (X i)) (hC : ∀ i, MeasurableSet (C i))
    (hf : ∀ᶠ i in atTop, MemLp (f i) 2 (μ i)) {B L : ℝ}
    (hb : ∀ᶠ i in atTop, variance (f i) (μ i) ≤ B)
    (hm : Tendsto (fun i => (μ i).real (C i)) atTop (𝓝 1))
    (hc : Tendsto (fun i => ∫ x in C i, f i x ∂μ i) atTop (𝓝 L)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 L) := by
  let m i := (μ i).real (C i)
  let v i := (∫ x in C i, f i x ∂μ i) / m i
  let a i := ∫ x, f i x ∂μ i
  have hpos : ∀ᶠ i in atTop, 0 < m i := hm.eventually (Ioi_mem_nhds zero_lt_one)
  have hv : Tendsto v atTop (𝓝 L) := by
    simpa only [v, m, Pi.div_def, div_one] using hc.div hm one_ne_zero
  have ratio : Tendsto (fun i => (1 - m i) / m i * B) atTop (𝓝 0) := by
    simpa only [m, Pi.div_apply, sub_self, zero_div, zero_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).div hm one_ne_zero).mul_const B
  have bound : ∀ᶠ i in atTop, |v i - a i| ≤ Real.sqrt ((1 - m i) / m i * B) := by
    filter_upwards [hf,hb,hpos] with i hi hiB hi0
    have hle : m i ≤ 1 := (measureReal_mono (subset_univ (C i))).trans_eq probReal_univ
    exact (abs_setIntegral_div_sub_integral_le_sqrt_variance hi (hC i) hi0).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hiB (div_nonneg (sub_nonneg.mpr hle) hi0.le)))
  have diff : Tendsto (fun i => v i - a i) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) bound
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp ratio)
  simpa only [sub_sub_cancel, sub_zero] using hv.sub diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A positive-mass set in an actual closed row determines its pointed Nash
entropy up to an error controlled by its missing mass and the scalar floor
at the earlier slice. The pole may lie on the final time of the closed flow. -/
theorem closedKernel_conditional_potential_error {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction N} (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcar : Icc a t ⊆ D.carrier) (x : N)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (C : Set N) (hC : MeasurableSet C) :
    let g := S.family.metric
    let μ := conjugateKernelMeasure g K t x s
    let m := μ.real C
    let n : ℝ := Module.finrank ℝ E
    0 < m →
      |(∫ y in C, kernelPotential g K s t x y ∂μ) / m - n / 2 - pointedNashEntropy g K s t x| ≤
        Real.sqrt ((1 - m) / m * (n - 2 * (t-s) * Rmin)) := by
  intro g μ m n hm
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hle : m ≤ 1 := (measureReal_mono (subset_univ C)).trans_eq probReal_univ
  have hv := kernelPotential_variance_le S hS hK hg has hst htb hflow hcar
    (Nat.pos_of_ne_zero (NeZero.ne _)) x Rmin hR
  have hf : MemLp (kernelPotential g K s t x) 2 μ :=
    (kernelPotential_contMDiff hK has hst htb x).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [pointedNashEntropy_eq_integral_potential hK has hst htb x, sub_sub_sub_cancel_right]
  exact (abs_setIntegral_div_sub_integral_le_sqrt_variance hf hC hm).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (div_nonneg (sub_nonneg.mpr hle) hm.le)))

end RicciFlow.VolumeDichotomy
