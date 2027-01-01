/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoff

/-!
# Continuous small constants for actual Ricci-flow heat cutoffs

The existing explicit scale, decay and radius functions depend continuously
on their real parameters wherever the scale is positive. Replacing the input
radius parameter by `min α 1` gives universal moving outer and core constants
with `0 < c₁ ≤ c₀ < 1`, for every `α > 0` and `K ≥ 0`. The same constants work
before any manifold, actual Ricci flow, physical radius, time or center is chosen.

The actual cutoff is produced by the existing theorem on the smaller fixed
terminal ball. Its moving support remains inside the ORIGINAL `α`-ball.
The same output has joint lower barriers throughout the closed slab and is
a viscosity subsolution with past tests through the terminal face. The
actual-Ricci scope does not establish the inherited super-Ricci source setting.
-/
set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

/-- The actual scale depends jointly continuously on both real parameters. -/
theorem continuous_localHeatCutoffScale :
    Continuous (fun p : ℝ × ℝ => localHeatCutoffScale p.1 p.2) := by
  unfold localHeatCutoffScale
  fun_prop

/-- Joint continuity of the actual decay coefficient for every positive radius
parameter. No restriction on `K` or positive-dimension assumption is needed. -/
theorem continuousOn_localHeatCutoffDecay (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => localHeatCutoffDecay n p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  have hnum : Continuous (fun p : ℝ × ℝ =>
      (4 * (n - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 +
        p.2 * (localHeatCutoffScale p.1 p.2) ^ 2 / 2 + 3) ^ 2) :=
    ((continuous_const.add
      ((continuous_snd.mul (continuous_localHeatCutoffScale.pow 2)).div_const 2)).add
        continuous_const).pow 2
  have hden : Continuous (fun p : ℝ × ℝ => 2 * (localHeatCutoffScale p.1 p.2) ^ 2) :=
    continuous_const.mul (continuous_localHeatCutoffScale.pow 2)
  intro p hp
  have hne : 2 * (localHeatCutoffScale p.1 p.2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (localHeatCutoffScale_pos hp.1).ne')
  exact (hnum.continuousAt.div hden.continuousAt hne).continuousWithinAt

/-- Joint continuity of the original moving outer-radius coefficient. -/
theorem continuous_localHeatCutoffOuterRadius :
    Continuous (fun p : ℝ × ℝ => localHeatCutoffOuterRadius p.1 p.2) :=
  continuous_const.mul continuous_localHeatCutoffScale

/-- The actual common core radius and plateau value depend continuously on
positive `α` and arbitrary real `K`, including `K = 0` and dimension one. -/
theorem continuousOn_localHeatCutoffCoreRadius (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => localHeatCutoffCoreRadius n p.1 p.2)
      (Ioi 0 ×ˢ univ) :=
  (continuous_localHeatCutoffScale.continuousOn.div_const 2).inf
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_localHeatCutoffDecay n).neg).div_const 2)

/-- A universal outer-radius coefficient normalized to be strictly smaller
than one on `α > 0`, `K ≥ 0`. It has no geometric or physical-scale argument. -/
def localHeatCutoffNormalizedOuterRadius (α K : ℝ) : ℝ :=
  localHeatCutoffOuterRadius (min α 1) K

/-- A universal positive core-radius and plateau coefficient, normalized
using the same smaller terminal-ball parameter as the outer radius. -/
def localHeatCutoffNormalizedCoreRadius (n : ℕ) (α K : ℝ) : ℝ :=
  localHeatCutoffCoreRadius n (min α 1) K

/-- The normalized outer radius is jointly continuous even at the parameter
junction `α = 1` and the curvature boundary `K = 0`. -/
theorem continuous_localHeatCutoffNormalizedOuterRadius :
    Continuous (fun p : ℝ × ℝ => localHeatCutoffNormalizedOuterRadius p.1 p.2) :=
  continuous_localHeatCutoffOuterRadius.comp
    ((continuous_fst.inf continuous_const).prodMk continuous_snd)

/-- The normalized core is jointly continuous throughout the positive-radius
parameter domain. In particular it is continuous on `α > 0`, `K ≥ 0`. -/
theorem continuousOn_localHeatCutoffNormalizedCoreRadius (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => localHeatCutoffNormalizedCoreRadius n p.1 p.2)
      (Ioi 0 ×ˢ univ) :=
  (continuousOn_localHeatCutoffCoreRadius n).comp
    ((continuous_fst.inf continuous_const).prodMk continuous_snd).continuousOn
    (by
      intro p hp
      change 0 < min p.1 1 ∧ p.2 ∈ (univ : Set ℝ)
      exact ⟨lt_min hp.1 zero_lt_one, mem_univ _⟩)

/-- The normalized constants satisfy the strict small-constant convention
for all allowed parameters; dimension one and zero curvature are included. -/
theorem localHeatCutoffNormalized_radii (n : ℕ) {α K : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) :
    0 < localHeatCutoffNormalizedCoreRadius n α K ∧
      localHeatCutoffNormalizedCoreRadius n α K ≤ localHeatCutoffNormalizedOuterRadius α K ∧
      localHeatCutoffNormalizedOuterRadius α K < 1 := by
  have hβ : 0 < min α 1 := lt_min hα zero_lt_one
  refine ⟨localHeatCutoffCoreRadius_pos n hβ,
    localHeatCutoffCoreRadius_le_outer n hβ, ?_⟩
  have he : Real.exp (-K) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hK)
  have hm : min α 1 * Real.exp (-K) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he hβ.le).trans
      (by simpa only [mul_one] using min_le_right α (1 : ℝ))
  unfold localHeatCutoffNormalizedOuterRadius localHeatCutoffOuterRadius localHeatCutoffScale
  nlinarith

open Bundle RicciFlow.Analysis.Heat.Evolving
open Geometry.Riemannian Geometry.Curvature Analysis.Parabolic Tensor0SBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- One actual local heat cutoff with continuous universal small constants.
The curvature hypothesis and final support use the original terminal `α`-ball,
while construction uses its contained `min α 1`-ball. All physical radii and
closed time faces are retained. The SAME cutoff has joint lower barriers and
the resulting past-tested viscosity inequality. -/
theorem exists_local_heat_cutoff_normalized_with_barrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2) :
    ∃ u : ℝ → M → ℝ,
      IsBarrierHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) ∧
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ∀ s ∈ Icc (t₀ - r ^ 2) t₀,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (S.base.metric s) O y <
            ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ∧
        {y | riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ⊆
          {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r)} ∧
        ∀ y, riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K * r) →
          localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  have hβ : 0 < min α 1 := lt_min hα zero_lt_one
  have hball : {y | riemannianEDistOf (S.base.metric t₀) O y <
      ENNReal.ofReal (min α 1 * r)} ⊆
      {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r)} :=
    fun _ hy => hy.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left α 1) hr.le))
  obtain ⟨u, hbar, hu, hbounds, hvisc, hprops⟩ := exists_local_heat_cutoff_with_barrier
    S hS hr hβ hK hslab hreg hg O (fun s hs y hy => hRic s hs y (hball hy))
  refine ⟨u, hbar, hu, hbounds, hvisc, ?_⟩
  intro s hs
  obtain ⟨hc, hsupport, hcontain, hplateau⟩ := hprops s hs
  exact ⟨hc, hsupport, hcontain.trans hball, hplateau⟩

/-- Compatibility projection retaining the original public signature. -/
theorem exists_local_heat_cutoff_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ r α K : ℝ} (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (hslab : Icc (t₀ - r ^ 2) t₀ ⊆ D.carrier)
    (hreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (t₀ - r ^ 2) t₀)
    (O : M)
    (hRic : ∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2) :
    ∃ u : ℝ → M → ℝ,
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (t₀ - r ^ 2) t₀ ×ˢ univ) ∧
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ y, u s y ∈ Icc 0 1) ∧
      IsViscosityHeatSubsolutionOn S.base.metric u (t₀ - r ^ 2) t₀ ∧
      ∀ s ∈ Icc (t₀ - r ^ 2) t₀,
        IsCompact (tsupport (u s)) ∧
        tsupport (u s) ⊆
          {y | riemannianEDistOf (S.base.metric s) O y <
            ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ∧
        {y | riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedOuterRadius α K * r)} ⊆
          {y | riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r)} ∧
        ∀ y, riemannianEDistOf (S.base.metric s) O y <
          ENNReal.ofReal (localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K * r) →
          localHeatCutoffNormalizedCoreRadius (Module.finrank ℝ E) α K ≤ u s y := by
  obtain ⟨u, _, hrest⟩ := exists_local_heat_cutoff_normalized_with_barrier
    S hS hr hα hK hslab hreg hg O hRic
  exact ⟨u, hrest⟩

end DifferentialGeometry.PDE.RicciFlow
