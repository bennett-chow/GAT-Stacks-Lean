/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedEnergyEvolution
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Bamler.Entropy.KernelPotentialLower
import RicciFlow.Bamler.Entropy.NashDoubling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Completeness

/-!
# Uniform bounds on the inner slab for weighted energy estimates

The outer entropy assumption at scale `2*r²` supplies uniform potential,
exponential mass and energy-source control on `[T-1.9*r²,T)`. This is the
slab used for the time cutoff in Bamler III `Prop_improved_L2`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The uniform lower-potential constant on the interior slab, selected
before the flow, radius or pole. -/
def weightedPotentialLowerConstant (n : ℕ) (Y : ℝ) : ℝ :=
  max 0 (Y + Real.log (kernelBound n (10 * n)) + (n : ℝ) / 2 * Real.log (4 * Real.pi))

/-- A uniform source constant depending only on dimension and the outer
Nash entropy budget. No geometric or scale data enter its definition. -/
def weightedEnergySourceConstant (n : ℕ) (Y : ℝ) : ℝ :=
  (8 * (weightedPotentialLowerConstant n Y) ^ 2 + 40 * (n : ℝ) ^ 2 + 5 * n / 8) *
    Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The universal scalar lower bound on the inner slab, derived from the
elapsed time since the outer face. No kernel or entropy assumption is needed. -/
theorem scalar_curvature_ge_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a t T r : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T)
    (x : M) : -5 * (Module.finrank ℝ E : ℝ) / r ^ 2 ≤ metricScalarAt (S.base.metric t) x := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hstart : T - 2 * r ^ 2 < t := by linarith only [ht.1, hr2]
  have hR := scalar_curvature_ge_neg_dim_div_two_time_of_complete S hS hstart
    (show Icc (T - 2 * r ^ 2) t ⊆ J.carrier from
      fun s hs => hcarrier ⟨ha.trans hs.1, hs.2.trans ht.2.le⟩)
    (show Ioo (T - 2 * r ^ 2) t ⊆ J.regular from
      fun s hs => hflow ⟨ha.trans_lt hs.1, hs.2.trans ht.2⟩)
    (fun s _ => RiemannianMetricComplete.of_compact (S.base.metric s)) x
  change -n / (2 * (t - (T - 2 * r ^ 2))) ≤ metricScalarAt (S.base.metric t) x at hR
  apply le_trans ?_ hR
  change -5 * n / r ^ 2 ≤ -n / (2 * (t - (T - 2 * r ^ 2)))
  apply (div_le_div_iff₀ hr2 (mul_pos two_pos (sub_pos.mpr hstart))).mpr
  have hdelay := mul_le_mul_of_nonneg_left
    (show r ^ 2 ≤ 10 * (t - (T - 2 * r ^ 2)) by linarith only [ht.1]) hn
  nlinarith only [hdelay]

private theorem inner_scalar_deficit {n t T r : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    (ht : T - (19 / 10) * r ^ 2 ≤ t) :
    -(-5 * n / r ^ 2) * (T - t) ≤ 10 * n := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have htime : T - t ≤ 2 * r ^ 2 := by linarith only [ht, hr2]
  have h := mul_le_mul_of_nonneg_left htime (show 0 ≤ 5 * n / r ^ 2 by positivity)
  have he : (5 * n / r ^ 2) * (2 * r ^ 2) = 10 * n := by
    field_simp [hr.ne']
    ring
  rw [he] at h
  simpa only [neg_mul, neg_div, neg_neg] using h

variable [NeZero (Module.finrank ℝ E)]

/-- The exponential mass is uniformly bounded away from the initial face,
without any entropy lower bound or connectedness assumption. -/
theorem integral_exp_kernelPotential_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      Real.exp (11 * (Module.finrank ℝ E : ℝ) * α) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hat : a < t := by linarith only [ha, ht.1, hr2]
  have hR := scalar_curvature_ge_on_inner_slab S hS hflow hcarrier ha hr ht
  have hM := integral_exp_kernelPotential_le S hS hflow hg hK hat.le ht.2 hTb p hα hR
  have hdef := inner_scalar_deficit (Nat.cast_nonneg (Module.finrank ℝ E)) hr ht.1
  apply hM.trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_right hdef hα.1
  nlinarith only [hh]

variable [ConnectedSpace M]

/-- The outer Nash bound produces a uniform actual-potential lower bound
on the entire inner slab, at arbitrary radius and base time. -/
theorem kernelPotential_ge_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) (x : M) :
    -weightedPotentialLowerConstant (Module.finrank ℝ E) Y ≤
      kernelPotential S.base.metric K t T p x := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hat : a < t := by linarith only [ha, ht.1, hr2]
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hR := scalar_curvature_ge_on_inner_slab S hS hflow hcarrier ha hr ht
  have hdef := inner_scalar_deficit (Nat.cast_nonneg (Module.finrank ℝ E)) hr ht.1
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn p
  have hNcomp := hmono
    (show T - t ∈ Ioc (0 : ℝ) (T - a) from ⟨sub_pos.mpr ht.2, sub_le_sub_left hat.le T⟩)
    (show 2 * r ^ 2 ∈ Ioc (0 : ℝ) (T - a) from
      ⟨mul_pos two_pos hr2, by linarith only [ha]⟩)
    (show T - t ≤ 2 * r ^ 2 by linarith only [ht.1, hr2])
  simp only [sub_sub_cancel] at hNcomp
  have hK' := hK.restrict hg le_rfl (hat.trans ht.2) hTb
  exact kernelPotential_ge_neg_entropy_bound S hS hK' (hg.mono le_rfl hTb)
    hflow hcarrier hat.le ht.2 le_rfl hn (-5 * (Module.finrank ℝ E : ℝ) / r ^ 2)
    hR (10 * (Module.finrank ℝ E : ℝ)) (by positivity) hdef p (hN.trans hNcomp) x

/-- The source differential energy inequality with a constant depending only
on dimension and the outer entropy bound; all auxiliary lower bounds and
weighted mass estimates are produced from the actual flow and kernel. -/
theorem neg_deriv_weighted_energy_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun s => kernelPotential S.base.metric K s T p
    let w := fun s => perelmanDifferentialBracket (S.base.metric s) (T - s) (f s)
    let R := fun s => metricScalarAt (S.base.metric s);
    -deriv (fun s => ∫ x, (w s x + (T - s) * R s x) * Real.exp (α * f s x)
      ∂conjugateKernelMeasure S.base.metric K T p s) t ≤
      weightedEnergySourceConstant (Module.finrank ℝ E) Y / (T - t) -
      ((T - t) / 8) * ∫ x, Real.exp (α * f t x) *
        (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
          normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  let n : ℝ := Module.finrank ℝ E
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) Y
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have haα : 0 ≤ α := hα.1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hat : a < t := by linarith only [ha, ht.1, hr2]
  have hτ : 0 < T - t := sub_pos.mpr ht.2
  have hB : 0 ≤ B := le_max_left _ _
  have hsmall : α * (2560 * (n + 2)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hα.2
  have hna := mul_nonneg hn haα
  have hhalf : α ≤ 1 / 2 := by nlinarith only [hsmall, hna]
  have hone : α ≤ 1 := hhalf.trans (by norm_num)
  have hpot := kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb ht p hN
  have hbound := neg_deriv_integral_exp_kernelPotential_energy_le S hS hflow hg hK
    ⟨hat, ht.2⟩ hTb p hα hB hpot
  have hmass := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    ha hr hTb ht p ⟨haα, hhalf⟩
  have hmexp : Real.exp (11 * n * α) ≤ Real.exp (11 * n) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hone (show 0 ≤ 11 * n by positivity)])
  have hM := hmass.trans hmexp
  have hcoeff : (8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8 ≤
      8 * B ^ 2 + 40 * n ^ 2 + 5 * n / 8 := by
    have hh := mul_le_mul_of_nonneg_left hone (show 0 ≤ 8 * B ^ 2 + 40 * n ^ 2 by positivity)
    linarith only [hh]
  have hC : (((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / (T - t)) *
      (∫ x, Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      weightedEnergySourceConstant (Module.finrank ℝ E) Y / (T - t) := by
    calc
      _ ≤ (((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / (T - t)) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ ((8 * B ^ 2 + 40 * n ^ 2 + 5 * n / 8) / (T - t)) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff hτ.le) (Real.exp_pos _).le
      _ = _ := by dsimp only [weightedEnergySourceConstant, B, n]; ring
  exact hbound.trans (sub_le_sub_right hC _)

end RicciFlow.Bamler.Structure
