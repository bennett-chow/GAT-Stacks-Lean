/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # A central entropy bound controls a whole actual P-star ball

The entropy adjustment in Bamler III `Prop_Quantitative_Strat_preliminary`
is made explicit using `Prop_NN_variation_bound` and paper I's two-scale
comparison. We retain a half-radius interior margin at the target pole.
The scalar lower bound comes from elapsed time, not an extra hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Entropy

/-- A radius-independent entropy loss for points in a unit-relative P-star
ball and target radii at most half the original radius. -/
def parabolicBallNashLowerBudget (n : ℕ) (Y : ℝ) : ℝ :=
  nashTransportLowerBudget n (-(n : ℝ) / 2) (Y + (n : ℝ) / 2 * Real.log 3) 2 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- One central Nash bound controls every positive radius at most R/2 at
every point in the actual radius-R P-star ball. The only past-time buffer
is the original a ≤ T(o)-2R². The constant depends only on n and Y. -/
theorem pointedNashEntropy_ge_of_mem_kernelParabolicBall
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b Y ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (o z : M × ℝ) (R : ℝ≥0) (hR : 0 < (R : ℝ))
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) (hz : z ∈ kernelParabolicBall hK o R)
    (hρ : ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1) :
    -parabolicBallNashLowerBudget (Module.finrank ℝ E) Y ≤
      pointedNashEntropy S.base.metric K (z.2 - ρ ^ 2) z.2 z.1 := by
  let n : ℝ := Module.finrank ℝ E
  let r := o.2 - (R : ℝ) ^ 2
  let s := o.2 - (3 / 2) * (R : ℝ) ^ 2
  have hn : 0 < Module.finrank ℝ E := NeZero.pos _
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hR2 : 0 < (R : ℝ) ^ 2 := sq_pos_of_pos hR
  obtain ⟨hbase, hob, hzt, hzb, hzup, hW⟩ := hz
  change r ≤ z.2 at hzt
  change z.2 ≤ o.2 + (R : ℝ) ^ 2 at hzup
  have has : a ≤ s := by dsimp only [s]; linarith only [hao, hR2]
  have hsr : s < r := by dsimp only [s, r]; linarith only [hR2]
  have hro : r ≤ o.2 := sub_le_self _ hR2.le
  have hgap : r - s = (R : ℝ) ^ 2 / 2 := by dsimp only [s, r]; ring
  have hscalar (x : M) : -n / (R : ℝ) ^ 2 ≤ metricScalarAt (S.base.metric s) x := by
    have hstart : o.2 - 2 * (R : ℝ) ^ 2 < s := by
      dsimp only [s]; linarith only [hR2]
    have hh := scalar_curvature_ge_neg_dim_div_two_time_of_complete S hS hstart
      (fun t (ht : t ∈ Icc (o.2 - 2 * (R : ℝ) ^ 2) s) =>
        hcarrier ⟨hao.trans ht.1, ht.2.trans ((hsr.le.trans hro).trans hob)⟩)
      (fun t (ht : t ∈ Ioo (o.2 - 2 * (R : ℝ) ^ 2) s) =>
        hflow ⟨hao.trans_lt ht.1, ht.2.trans_le ((hsr.le.trans hro).trans hob)⟩)
      (fun t _ => RiemannianMetricComplete.of_compact (S.base.metric t)) x
    change -n / (2 * (s - (o.2 - 2 * (R : ℝ) ^ 2))) ≤ _ at hh
    rwa [show 2 * (s - (o.2 - 2 * (R : ℝ) ^ 2)) = (R : ℝ) ^ 2 by
      dsimp only [s]; ring] at hh
  have hflowo : Ioo a o.2 ⊆ J.regular := (Ioo_subset_Ioo le_rfl hob).trans hflow
  have hcarriero : Icc a o.2 ⊆ J.carrier := (Icc_subset_Icc le_rfl hob).trans hcarrier
  have htwo := pointedNashEntropy_two_scale S hS hK hg hob hflowo hcarriero hn hR2
    (show (R : ℝ) ^ 2 ≤ (3 / 2) * (R : ℝ) ^ 2 by linarith only [hR2])
    (show (3 / 2) * (R : ℝ) ^ 2 ≤ o.2 - a by linarith only [hao, hR2]) o.1 hscalar
  have hlog : ((3 / 2) * (R : ℝ) ^ 2) / (R : ℝ) ^ 2 *
      (1 - (2 * (-n / (R : ℝ) ^ 2) / n) *
        ((3 / 2) * (R : ℝ) ^ 2 - (R : ℝ) ^ 2)) = 3 := by
    field_simp
    ring
  have hcentral : -(Y + n / 2 * Real.log 3) ≤
      pointedNashEntropy S.base.metric K s o.2 o.1 := by
    have hh := htwo.2.1
    change pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1 -
      n / 2 * Real.log _ ≤ pointedNashEntropy S.base.metric K s o.2 o.1 at hh
    rw [hlog] at hh
    linarith only [hh, hN]
  have hRs (x : M) : (-n / 2) / (r - s) ≤ metricScalarAt (S.base.metric s) x := by
    rw [hgap, div_div_eq_mul_div]
    convert hscalar x using 1
    field_simp
  have hL : z.2 - r ≤ (4 : ℝ≥0) * (r - s) := by
    norm_num only [NNReal.coe_ofNat]
    rw [hgap]
    dsimp only [r]
    linarith only [hzup]
  have hsqrt : (R : ℝ) ≤ 2 * Real.sqrt (r - s) := by
    have hsq := Real.sq_sqrt (sub_pos.mpr hsr).le
    rw [hgap] at hsq
    have hs0 := Real.sqrt_nonneg (r - s)
    rw [hgap] at hs0 ⊢
    nlinarith only [hsq, hs0, hR, sq_nonneg ((R : ℝ) - 2 * Real.sqrt ((R : ℝ) ^ 2 / 2))]
  have htransport := pointedNashEntropy_ge_of_wassersteinOne_le (-n / 2)
    (Y + n / 2 * Real.log 3) 2 4 S hS hK hg hflow hcarrier has hsr hro hzt hob hzb
    hn o.1 z.1 hRs hL (hW.le.trans hsqrt) hcentral
  have hstarget : s ≤ z.2 - ρ ^ 2 := by
    have hsquare : ρ ^ 2 ≤ (R : ℝ) ^ 2 / 4 := by
      nlinarith only [hρ.1, hρ.2, hR, sq_nonneg (ρ - (R : ℝ) / 2)]
    dsimp only [s, r] at hzt ⊢
    linarith only [hzt, hsquare, hR2]
  exact pointedNashEntropy_ge_of_reference_le S hS hK hg hzb
    ((Ioo_subset_Ioo le_rfl hzb).trans hflow)
    ((Icc_subset_Icc le_rfl hzb).trans hcarrier) hn has hstarget
    (sub_lt_self _ (sq_pos_of_pos hρ.1)) z.1 htransport

end RicciFlow.Bamler.Entropy
