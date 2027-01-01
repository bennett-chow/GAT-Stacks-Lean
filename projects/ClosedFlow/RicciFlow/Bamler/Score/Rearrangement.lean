/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Rearrangement.UpperIntegral
import RicciFlow.Bamler.Score.Moments

/-!
# The original rearrangement Claim in Bamler Proposition 4.2

All five source conclusions use the literal closed-tail supremum of the same
actual later-pole score under the same earlier conjugate-kernel measure.
The scalar Gaussian profile has variance one; the source heat normalization
is explicitly `1 / sqrt (2 * (t-s))`, hence `1 / sqrt 2` on `[0,1]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Score

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All five displayed conclusions of the original Proposition 4.2 Claim,
plus its antitonicity and uniform boundedness, from the actual kernel geometry.
The source measures and first-entry score are never replaced. -/
theorem kernelScore_upperRearrangement_source_claims
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun z => (g z).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1) :
    let μ := conjugateKernelMeasure g K t x s
    let q := kernelScore K t s x v
    let h := upperRearrangement μ q
    AntitoneOn h (Ioo 0 1) ∧
      (∃ L U : ℝ, ∀ u ∈ Ioo 0 1, h u ∈ Icc L U) ∧
      (∀ p : ℝ, 1 ≤ p → (∫ y, |q y| ^ p ∂μ) = ∫ u in (0 : ℝ)..1, |h u| ^ p) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ A : Set M, MeasurableSet A →
        (∫ y in A, max (q y) 0 ^ p ∂μ) ≤ ∫ u in (0 : ℝ)..μ.real A, max (h u) 0 ^ p) ∧
      (∫ u in (0 : ℝ)..1, h u) = 0 ∧
      (∀ u ∈ Ioo 0 1,
        u * h u ≤ (∫ z in (0 : ℝ)..u, h z) ∧
        (∫ z in (0 : ℝ)..u, h z) ≤ standardGaussianProfile u / Real.sqrt (2 * (t - s)) ∧
        (∫ z in u..1, h z) ≤ (1 - u) * h u ∧
        -(standardGaussianProfile u / Real.sqrt (2 * (t - s))) ≤ ∫ z in u..1, h z) := by
  let μ := conjugateKernelMeasure g K t x s
  let q := kernelScore K t s x v
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hq : Continuous q := (kernelScore_contMDiff hK has hst htb x v).continuous
  obtain ⟨L, hL⟩ := (isCompact_range hq).bddBelow
  obtain ⟨U, hU⟩ := (isCompact_range hq).bddAbove
  have hbounds : ∀ y, q y ∈ Icc L U := fun y => ⟨hL ⟨y, rfl⟩, hU ⟨y, rfl⟩⟩
  have hb' : ∃ L U : ℝ, ∀ y, q y ∈ Icc L U := ⟨L, U, hbounds⟩
  have hc : (∫ y, q y ∂μ) = 0 := kernelScore_centered hK has hst htb x v
  have hd : 0 < Real.sqrt (2 * (t - s)) := Real.sqrt_pos.mpr (by linarith)
  have hset : ∀ A : Set M, MeasurableSet A →
      (∫ y in A, q y ∂μ) ≤ (1 / Real.sqrt (2 * (t - s))) * standardGaussianProfile (μ.real A) := by
    intro A hA
    have hs := (le_abs_self (∫ y in A, q y ∂μ)).trans
      (abs_integral_kernelScore_set_le_of_unit hK hg has hst htb hSR x v hv hA)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hs
  refine ⟨antitoneOn_upperRearrangement μ hb',
    ⟨L, U, fun u hu => upperRearrangement_mem_Icc μ hbounds hu⟩,
    fun p hp => integral_abs_rpow_upperRearrangement μ hq.measurable hb' hp,
    fun p hp A hA => setIntegral_pos_rpow_le_upperRearrangement μ hq.measurable hb' hp hA,
    integral_upperRearrangement_eq_zero μ hq.measurable hb' hc, ?_⟩
  intro u hu
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    upperRearrangement_integral_bounds_of_gaussian_set_bound μ hq.measurable hb' hc
      (one_div_pos.mpr hd) hset hu

/-- The paper's normalized `[0,1]` profile is the variance-two heat profile
`I(u)/sqrt 2`, not the variance-one profile alone. -/
theorem kernelScore_upperRearrangement_profile_normalized
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha0 : a ≤ 0) (h1b : 1 ≤ b)
    (hSR : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun z => (g z).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g 1).inner x v v = 1)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    let h := upperRearrangement (conjugateKernelMeasure g K 1 x 0) (kernelScore K 1 0 x v)
    u * h u ≤ (∫ z in (0 : ℝ)..u, h z) ∧
      (∫ z in (0 : ℝ)..u, h z) ≤ standardGaussianProfile u / Real.sqrt 2 ∧
      (∫ z in u..1, h z) ≤ (1 - u) * h u ∧
      -(standardGaussianProfile u / Real.sqrt 2) ≤ ∫ z in u..1, h z := by
  simpa only [sub_zero, mul_one] using
    (kernelScore_upperRearrangement_source_claims hK hg ha0 zero_lt_one h1b hSR x v hv).2.2.2.2.2
      u hu

end RicciFlow.Bamler.Score
