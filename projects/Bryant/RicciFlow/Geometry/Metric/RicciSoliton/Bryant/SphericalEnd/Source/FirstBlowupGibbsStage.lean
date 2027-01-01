/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteCoreEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalVariance
import RicciFlow.Bamler.Entropy.KernelWeightedMeasure

/-! # Localized entropy comparison on the actual closed first-blowup slabs -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)

/-- Uniform pointed potential variance at the actual terminal pole of each first stage.
The scalar estimate uses one unit of earlier smooth Ricci flow. -/
theorem variance_marked_kernel_le (n : ℕ) {s : ℝ} (hwait : a + 1 < s) (hs : s < b) :
    let K := B.normalizedKernel n (B.kernel n)
    variance (kernelPotential (B.metric n) K s b (B.physicalPole n))
      (conjugateKernelMeasure (B.metric n) K b (B.physicalPole n) s) ≤ 4+4*(b-s) := by
  let Sol := B.solution n
  let G := B.metric n
  let K := B.normalizedKernel n (B.kernel n)
  let u := s - 1
  have hu : u < s := sub_lt_self _ zero_lt_one
  have hslab : Icc u b ⊆ B.interval.carrier := by
    intro r hr
    exact ⟨(by dsimp [u] at hr; linarith only [hwait,hr.1]),hr.2⟩
  have hreg : Ioo u b ⊆ B.interval.regular := fun _ h => ⟨lt_of_le_of_lt
    (show a ≤ u by dsimp [u]; linarith) h.1,h.2⟩
  have hflow := B.ricci n
  have hS : IsSolutionOn Sol := hflow.isSolutionOn_of_ordConnected ordConnected_Ioc
    (hu.trans hs) hslab
  have hK := B.rescaled n u b (hu.trans hs) hslab
  have hR (y : S.Space) : -2 ≤ metricScalarAt (G s) y := by
    have hh := scalar_curvature_ge_neg_dim_div_two_time_of_complete Sol hS hu
      (fun z hz => hslab ⟨hz.1,hz.2.trans hs.le⟩)
      (fun z hz => hreg ⟨hz.1,hz.2.trans hs⟩)
      (fun z _ => RiemannianMetricComplete.of_compact (G z)) y
    change -(Module.finrank ℝ (Euc 4) : ℝ) / (2*(s-u)) ≤ metricScalarAt (G s) y at hh
    norm_num [u,Euc] at hh
    exact hh
  have hh := kernelPotential_variance_le Sol hS hK
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab)
    hu.le hs le_rfl hreg hslab (by simp) (B.physicalPole n) (-2) hR
  apply hh.trans
  simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat]
  linarith

/-- Reference volume and heat probability are evaluated on the very same measurable
windows of the original physical slab. -/
theorem marked_nash_le_finite_core_partition (n : ℕ) {s : ℝ} (hwait : a + 1 < s)
    (hs : s < b) (F : Finset ℕ) (U : ℕ → Set S.Space) (w : ℕ → ℝ)
    (hm : ∀ i ∈ F, MeasurableSet (U i)) (hd : (F : Set ℕ).PairwiseDisjoint U) :
    let g := B.metric n
    let K := B.normalizedKernel n (B.kernel n)
    let x := B.physicalPole n
    let Ω := conjugateKernelMeasure g K b x s
    let m := riemannianVolumeMeasure (𝓡 4) S.Space (g s)
    let q := ∑ i ∈ F, Ω.real (U i)
    0 < q → pointedNashEntropy g K s b x + 2 ≤
      (∑ i ∈ F, Ω.real (U i) * w i) / q +
        Real.log ((perelmanDensityPrefactor 4 (b-s) * ∑ i ∈ F, m.real (U i) * Real.exp (-w i)) / q)
        + Real.sqrt ((1-q)/q * (4+4*(b-s))) := by
  intro g K x Ω m q hq
  have hst : s ∈ Ioc a b := ⟨by linarith,hs.le⟩
  have hK := B.rescaled n s b hs (ordConnected_Ioc.out hst B.greatest.1)
  let : IsProbabilityMeasure Ω := hK.isProbabilityMeasure_conjugate le_rfl hs.le le_rfl x
  let : IsFiniteMeasure m := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let f := kernelPotential g K s b x
  have hcont := (kernelPotential_contMDiff hK le_rfl hs le_rfl x).continuous
  have hlp : MemLp f 2 Ω := hcont.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hr := conjugateKernelMeasure_eq_perelmanWeightedMeasure hK le_rfl hs le_rfl x
  have hΩ : Ω = m.withDensity (fun y => ENNReal.ofReal
      (perelmanDensityPrefactor 4 (b-s) * Real.exp (-f y))) := by
    simpa only [perelmanWeightedMeasure,perelmanDensity,finrank_euclideanSpace_fin] using hr
  have hh := mean_potential_le_finite_core_partition (prefactor_pos 4 (sub_pos.mpr hs))
    hcont.measurable hΩ hlp F U w hm hd (fun i _ => measure_ne_top m _) hq
  have hsum : q ≤ 1 := by
    rw [show q = Ω.real (⋃ i ∈ F, U i) from
      (measureReal_biUnion_finset hd hm (fun i _ => measure_ne_top Ω _)).symm]
    exact measureReal_le_one
  have hvar := B.variance_marked_kernel_le n hwait hs
  have hmean : pointedNashEntropy g K s b x + 2 = ∫ y, f y ∂Ω := by
    have h := pointedNashEntropy_eq_integral_potential hK le_rfl hs le_rfl x
    change pointedNashEntropy g K s b x = (∫ y, f y ∂Ω) - _ at h
    simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat] at h
    linarith only [h]
  rw [hmean]
  exact hh.trans (add_le_add_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hvar (div_nonneg (sub_nonneg.mpr hsum) hq.le))) _)

end BryantBlueprint.FirstBlowupSlab
