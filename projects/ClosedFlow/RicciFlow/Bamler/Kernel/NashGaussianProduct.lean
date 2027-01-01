/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashGaussianLevelSet
import RicciFlow.Analysis.Heat.Evolving.TwoSetConcentration

/-!
# Two-pole kernel bounds from actual level-set separation

The two half-value level-set bounds are multiplied before applying actual
conjugate-kernel two-set concentration. The linear near probabilities retain
the denominator `8 * (t - r)` in the set-separation term. No minimizing
points of the open truncated level sets are assumed to exist.

This is the product step in Bamler I, arXiv:2008.07093v3,
`Lem_Gaussian_estimate`, near `eq_mutliply_a1a2`. It does not yet compare
the intermediate level-set distance with the original source-pole distance
or close the Gaussian bootstrap.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

private theorem mul_le_of_half_le
    {k₁ k₂ C F m₁ m₂ G : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hm₁ : m₁ ≤ 1) (hm₂ : m₂ ≤ 1)
    (h₁ : k₁ ≤ k₁ / 2 + C * m₁ + F)
    (h₂ : k₂ ≤ k₂ / 2 + C * m₂ + F)
    (hprod : m₁ * m₂ ≤ G) :
    k₁ * k₂ ≤ 4 * C ^ 2 * G + 8 * C * F + 4 * F ^ 2 := by
  have h₁' : k₁ ≤ 2 * C * m₁ + 2 * F := by linarith only [h₁]
  have h₂' : k₂ ≤ 2 * C * m₂ + 2 * F := by linarith only [h₂]
  have hm : m₁ + m₂ ≤ 2 := by linarith only [hm₁, hm₂]
  calc
    k₁ * k₂ ≤ (2 * C * m₁ + 2 * F) * (2 * C * m₂ + 2 * F) :=
      mul_le_mul h₁' h₂' hk₂ (hk₁.trans h₁')
    _ = 4 * C ^ 2 * (m₁ * m₂) + 4 * C * F * (m₁ + m₂) + 4 * F ^ 2 := by
      ring
    _ ≤ 4 * C ^ 2 * G + 4 * C * F * 2 + 4 * F ^ 2 := by
      apply add_le_add _ le_rfl
      exact add_le_add (mul_le_mul_of_nonneg_left hprod (by positivity))
        (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The product of two actual kernel values is bounded by the actual
intermediate distance between their half-value level sets inside one center
ball, together with explicit Gaussian far terms. Empty level sets and all
real radii are allowed; no distance-attainment hypothesis is needed. -/
theorem kernel_mul_le_level_set_distance_add_gaussian_tail
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w₁ w₂ : M) {x z : M} (hz : IsHnCenter S.family.metric K x t r z)
    (ρ : ℝ) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    let A := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
    let h := Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))
    let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
    let C := B * W * Real.exp (Real.sqrt A * (h + ρ))
    let F := B * W *
      Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)))
    let U₁ := {y | K x t w₁ s / 2 ≤ K y r w₁ s} ∩
      riemannianBallOf (S.family.metric r) z ρ
    let U₂ := {y | K x t w₂ s / 2 ≤ K y r w₂ s} ∩
      riemannianBallOf (S.family.metric r) z ρ
    K x t w₁ s * K x t w₂ s ≤
      4 * C ^ 2 * Real.exp (-(riemannianSetDist (S.family.metric r) U₁ U₂) ^ 2 /
        (8 * (t - r))) + 8 * C * F + 4 * F ^ 2 := by
  let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let A := (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin
  let h := Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))
  let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
  let C := B * W * Real.exp (Real.sqrt A * (h + ρ))
  let F := B * W *
    Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)))
  let U₁ := {y | K x t w₁ s / 2 ≤ K y r w₁ s} ∩
    riemannianBallOf (S.family.metric r) z ρ
  let U₂ := {y | K x t w₂ s / 2 ≤ K y r w₂ s} ∩
    riemannianBallOf (S.family.metric r) z ρ
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hk₁ : 0 ≤ K x t w₁ s := (hK.positive s t has (hsr.trans hrt) htb x w₁).le
  have hk₂ : 0 ≤ K x t w₂ s := (hK.positive s t has (hsr.trans hrt) htb x w₂).le
  have hB : 0 ≤ B := (div_pos
    (kernelBound_pos hn (le_max_left _ _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
    (Real.exp_pos _).le
  have h₁ : K x t w₁ s ≤ K x t w₁ s / 2 + C * ν.real U₁ + F :=
    kernel_le_level_mass_add_gaussian_tail S hS hK hg hflow hcarrier
      has hsr hrt htb hn Rmin hR w₁ hz ρ (div_nonneg hk₁ (by norm_num))
  have h₂ : K x t w₂ s ≤ K x t w₂ s / 2 + C * ν.real U₂ + F :=
    kernel_le_level_mass_add_gaussian_tail S hS hK hg hflow hcarrier
      has hsr hrt htb hn Rmin hR w₂ hz ρ (div_nonneg hk₂ (by norm_num))
  have hf₂ : Continuous (fun y => K y r w₂ s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hball : MeasurableSet (riemannianBallOf (S.family.metric r) z ρ) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (S.family.metric r) z) continuous_const).measurableSet
  have hU₂ : MeasurableSet U₂ :=
    (measurableSet_le measurable_const hf₂.measurable).inter hball
  have hSR (u : ℝ) (hu : u ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun d => (S.family.metric d).inner y v v) u := by
    have hd := metricDerivAt S hS
      ⟨u, hflow ⟨(has.trans hsr.le).trans_lt hu.1, hu.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric u) y (vec2 v v)) u at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
  have hprod := conjugateKernel_two_set_concentration hK hg (has.trans hsr.le)
    hrt htb hSR x U₁ U₂ hU₂
  exact mul_le_of_half_le hk₁ hk₂ hC hF
    (measureReal_le_one (μ := ν) (s := U₁))
    (measureReal_le_one (μ := ν) (s := U₂)) h₁ h₂ hprod

end RicciFlow.Bamler.Entropy
