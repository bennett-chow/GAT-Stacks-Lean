/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingHeatPotentialEnergy
import RicciFlow.Analysis.Parabolic.MovingDirichletQuotient
import DifferentialGeometry.Analysis.Parabolic.Energy.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Signed backward uniqueness under arbitrary smooth metric evolution -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed backward uniqueness on the whole closed slab. The metric is smooth
on a collar; the solution is smooth only in the open slab and continuous at its
endpoints. All energy identities and coefficient bounds are produced internally. -/
theorem heat_potential_eq_zero_of_terminal_zero
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    {J : Set ℝ} (hJ : IsOpen J) (hJab : Icc a b ⊆ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {V u : ℝ → M → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hVc : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ))
    (hV : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) t)
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  let D : RealTimeInterval := ⟨Icc a b, Ioo a b, a, left_mem_Icc.mpr hab.le,
    Ioo_subset_Icc_self, isOpen_Ioo, fun ht => Icc_mem_nhds ht.1 ht.2⟩
  let DJ : RealTimeInterval := ⟨J, J, a, hJab (left_mem_Icc.mpr hab.le),
    Subset.rfl, hJ, fun ht => hJ.mem_nhds ht⟩
  have hG : MetricFamilySmoothOn D g := metricFamilySmoothOn_of_contMDiffOn D g
    (hg.mono (prod_mono hJab Subset.rfl))
  have hGJ : MetricFamilySmoothOn DJ g := metricFamilySmoothOn_of_contMDiffOn DJ g hg
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let energy := fun t => ∫ x, (u t x) ^ 2 ∂μ t
  let dirichlet := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂μ t
  have hEcont : ContinuousOn energy (Icc a b) :=
    DifferentialGeometry.Analysis.Parabolic.continuousOn_integral_sq_of_metricFamilySmoothOn
      hG huc
  have hDcont : ContinuousOn dirichlet (Ioo a b) :=
    continuousOn_integral_normGradSqFun_of_metricFamilySmoothOn hG hu
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hVc.norm
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hAbound (t : ℝ) (ht : t ∈ Icc a b) (x : M) : |V t x| ≤ A :=
    (hA₀ ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨K, hK, L, hL, hgeom⟩ := exists_metric_energy_bounds hGJ isCompact_Icc hJab
  have hEnonneg (t : ℝ) : 0 ≤ energy t := integral_nonneg fun _ => sq_nonneg _
  have hDnonneg (t : ℝ) : 0 ≤ dirichlet t := integral_nonneg fun x =>
    normGradSqFun_nonneg (g t) (u t) x
  have hEd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_integral_sq_heat_potential hG ht hu (hpde t ht) (hV t ht).continuous
  have hDd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_integral_gradient_heat_potential hG ht hu (hpde t ht) (hV t ht)
  have hbounds (t : ℝ) (ht : t ∈ Ioo a b) (hpos : 0 < energy t) :
      (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 ≤
        (K + L) * (dirichlet t / energy t) + A ^ 2 / 2 ∧
      -(2 * (dirichlet t / energy t) + (2 * A + K)) * energy t ≤ deriv energy t := by
    let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
    have hLap := contMDiff_laplacian_leviCivita (g t) hs
    have hr : Continuous (metricVolumeRate g t) := continuousOn_univ.mp
      ((continuousOn_metricVolumeRate hG).comp (f := fun x : M => (t, x))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    let U : C(M, ℝ) := ⟨u t, hs.continuous⟩
    let Z : C(M, ℝ) := ⟨fun x => -laplacian (LeviCivita (g t)) (g t) (u t) x,
      hLap.continuous.neg⟩
    let W : C(M, ℝ) := ⟨V t, (hV t ht).continuous⟩
    let R : C(M, ℝ) := ⟨fun x => -metricVolumeRate g t x, hr.neg⟩
    have hgreen : dirichlet t = ∫ x, Z x * U x ∂μ t :=
      integral_normGradSqFun_eq_integral_neg_laplacian_mul (g t) hs
        (HasCompactSupport.of_compactSpace _)
    have herror : (∫ x, dirichletMetricError g u t x ∂μ t) ≤ L * dirichlet t := by
      have hec := continuous_dirichletMetricError hG ht hu
        (hLap.add ((hV t ht).mul hs)) (hpde t ht)
      have hei := hec.integrable_of_hasCompactSupport (μ := μ t)
        (HasCompactSupport.of_compactSpace _)
      have hdi := ((normGradSqFun_continuous (g t) hs).const_mul L).integrable_of_hasCompactSupport
        (μ := μ t) (HasCompactSupport.of_compactSpace _)
      rw [← integral_const_mul]
      apply integral_mono hei hdi
      intro x
      exact (hgeom t (Ioo_subset_Icc_self ht) x).2 (gradientFun (g t) (u t) x)
    apply integral_frequency_bounds_with_dirichlet_error (μ t) U Z W R rfl hpos hgreen
      (hDnonneg t) ?_ ?_ hA (hAbound t (Ioo_subset_Icc_self ht)) ?_ herror
    · simpa only [R, U, W, ContinuousMap.coe_mk, sub_neg_eq_add] using hEd t ht
    · simpa only [Z, U, W, ContinuousMap.coe_mk, neg_sq] using hDd t ht
    · intro x
      exact (neg_le_abs _).trans (hgeom t (Ioo_subset_Icc_self ht) x).1
  have hEzero : ∀ t ∈ Icc a b, energy t = 0 := by
    apply DifferentialGeometry.Analysis.eq_zero_of_terminal_zero_of_dirichlet_quotient_bounds
      hab (add_nonneg hK hL) (div_nonneg (sq_nonneg A) (by norm_num)) hEcont hDcont
      (fun t _ => hEnonneg t) (fun t _ => hDnonneg t)
      (fun t ht => (hEd t ht).differentiableAt.hasDerivAt)
      (fun t ht => (hDd t ht).differentiableAt.hasDerivAt)
      (fun t ht hp => (hbounds t ht hp).1) (fun t ht hp => (hbounds t ht hp).2)
    simp only [energy, hterminal, zero_pow (by decide : 2 ≠ 0), integral_zero]
  intro t ht x
  let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let : (μ t).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hslice : Continuous (u t) := continuousOn_univ.mp
    (huc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ y⟩))
  have hi := (hslice.pow 2).integrable_of_hasCompactSupport (μ := μ t)
    (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (u t y)) hi).mp (hEzero t ht)
  have hall := congrFun (MeasureTheory.Measure.eq_of_ae_eq hae (hslice.pow 2) continuous_const) x
  exact sq_eq_zero_iff.mp hall

end RicciFlow.Analysis.Parabolic
