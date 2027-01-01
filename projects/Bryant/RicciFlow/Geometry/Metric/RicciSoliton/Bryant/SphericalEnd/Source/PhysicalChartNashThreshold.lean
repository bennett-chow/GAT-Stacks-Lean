/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.ChartNashThreshold
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalVariance
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy

/-! # Local entropy regularity tests on the original compact physical heat rows -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Euclidean
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- On the original normalized compact Ricci flows, the variance and Fisher energy bounds
supply a Nash lower bound as soon as a single compact chart captures the true physical row.
The coordinate metric is in units of the square root of the given time lag. -/
theorem exists_original_physical_chart_nash_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ (j : ℕ) (s t : physicalWindow j), s < t →
      (s : ℝ) - 1 ∈ physicalWindow j → 2 * ((t : ℝ) - s) ≤ η → ∀ p : S.Space,
      let g := (B.originalSolution j).base.metric
      let K := B.normalizedKernel j
      let F := kernelPotential g K s t p
      let ν := conjugateKernelMeasure g K t p s
      ∀ (f χ : Euc 4 → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 χ →
      ∀ L : Set (Euc 4), IsCompact L → tsupport χ ⊆ L →
      ∀ e : Euc 4 → S.Space, Measurable e → (∀ x ∈ L, F (e x) = f x) →
      (chartHeatMeasure f L).map e ≤ ENNReal.ofReal (1 + η) • ν →
      (∀ x ∈ L, (χ x) ^ 2 ≤ 1) → (∀ x ∈ L, ‖fderiv ℝ χ x‖ ^ 2 ≤ η ^ 2) →
      (∀ x ∈ L, ‖fderiv ℝ f x‖ ^ 2 ≤
        (1 + η) * (((t : ℝ) - s) * normGradSqFun (g s) F (e x))) →
      (∫ x, (χ x) ^ 2 ∂chartHeatMeasure f L) ∈ Icc (1 - η) (1 + η) →
      -ε ≤ pointedNashEntropy g K s t p := by
  obtain ⟨η,hη,H⟩ := exists_chart_nash_tolerance (V := 8) hε (by norm_num)
  refine ⟨η,hη,?_⟩
  intro j s t hst hwait hlag p g K F ν f χ hf hχ L hL hs e he hFf hdom hχle hcut hgrad hm
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Sol := B.originalSolution j
  let a := (s : ℝ)-1
  have has : a < s := sub_lt_self _ zero_lt_one
  have hslab : Icc a (t : ℝ) ⊆ (originalInterval j).carrier := ordConnected_Ioc.out hwait t.2
  have hflow := B.ricci j
  have hSol : IsSolutionOn Sol := hflow.isSolutionOn_of_ordConnected ordConnected_Ioc
    (has.trans hst) hslab
  have hreg : Ioo a (t : ℝ) ⊆ (originalInterval j).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans
      (interior_subset_regular j)
  have hK : IsEvolvingHeatKernel g a t K := B.rescaled j a t (has.trans hst) hslab
  have hR (y : S.Space) : -2 ≤ metricScalarAt (g s) y := by
    have h := scalar_curvature_ge_neg_dim_div_two_time_of_complete Sol hSol has
      (fun z hz => hslab ⟨hz.1,hz.2.trans (show (s : ℝ) ≤ t from hst.le)⟩)
      (fun z hz => hreg ⟨hz.1,hz.2.trans hst⟩)
      (fun z _ => RiemannianMetricComplete.of_compact (g z)) y
    change -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) /
      (2*((s : ℝ)-a)) ≤ metricScalarAt (g s) y at h
    norm_num [a] at h
    exact h
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hE := kernelPotential_gradient_energy_le Sol hSol hK hg has.le hst le_rfl hreg hslab p hR
  have hV := kernelPotential_variance_le Sol hSol hK hg has.le hst le_rfl hreg hslab (by simp) p
    (-2) hR
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has.le hst.le le_rfl p
  have hFsm := kernelPotential_contMDiff hK has.le hst le_rfl p
  have hFc : Continuous F := hFsm.continuous
  let D := fun x => ((t : ℝ)-s) * normGradSqFun (g s) F x
  have hD : Continuous D := continuous_const.mul (normGradSqFun_contMDiff (g s) hFsm).continuous
  have hτ : 0 < (t : ℝ)-s := sub_pos.mpr hst
  have hn : Module.finrank ℝ (Euc 4) = 4 := by simp
  simp only [hn, Nat.cast_ofNat] at hE hV
  have he' : (∫ x, D x ∂ν) ≤ 2+η := by
    rw [show (∫ x, D x ∂ν) = ((t : ℝ)-s) * ∫ x, normGradSqFun (g s) F x ∂ν from
      integral_const_mul _ _]
    change (∫ x, normGradSqFun (g s) F x ∂ν) ≤ 4 / (2*((t : ℝ)-s)) - (-2) at hE
    apply (mul_le_mul_of_nonneg_left hE hτ.le).trans
    field_simp [hτ.ne']
    nlinarith
  have hv' : variance F ν ≤ 8 := by
    change variance F ν ≤ 4 - 2*((t:ℝ)-s)*(-2) at hV
    linarith [hη.2]
  have ht' := H f χ hf hχ L hL hs e he F D hFc.measurable
    (hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hD.measurable
    (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => mul_nonneg hτ.le (normGradSqFun_nonneg _ _ _)) hFf hv' he'
    hdom hχle hcut hgrad hm
  rw [pointedNashEntropy_eq_integral_potential hK has.le hst le_rfl p]
  simpa only [hn, Nat.cast_ofNat, show (4 : ℝ)/2 = 2 by norm_num] using ht'

end BryantBlueprint.PhysicalSourceSlabs
