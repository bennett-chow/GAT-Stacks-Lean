/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashChartTestBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWindowTransfer

/-! # Euclidean small-time bounded tests at regular points of a metric flow

A positive-dimensional regular chart and H-concentration suffice. Neither a
curvature bound on an approximating flow nor a parametrization of the
complement of the chart is required. -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u v
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf
private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel (EuclideanSpace ℝ (Fin n))
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

/-- Every regular chart pole of positive dimension attains all strict Gaussian
test thresholds in the full preceding heat law. -/
theorem eventually_regularChart_potential_test_gt {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart)
    [NeZero φ.dim] (p : φ.Carrier) (T : φ.times) (hT : (T : ℝ) ∈ φ.openTimes)
    (ψ : BoundedPotentialTest) (hψ : ψ.threshold <
      ∫ z : EuclideanSpace ℝ (Fin φ.dim), ψ.test (‖z‖ ^ 2 / 4)
        ∂euclideanHeatProbability (EuclideanSpace ℝ (Fin φ.dim))) :
    let x := φ.toSpaceTime (p,T)
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : (x.time : ℝ) - τ ∈ I, ∀ hτ : 0 < τ,
      let s : I := ⟨(x.time : ℝ)-τ,hs⟩
      ψ.threshold < intrinsicEarlierTest F φ.dim x s (sub_lt_self _ hτ) ψ := by
  intro x
  obtain ⟨b,hb,hbT⟩ := exists_lt_mem_times_of_mem_openTimes hI hl φ hT
  let a : ℝ := (b+T)/2
  have hba : b < a := by dsimp [a]; linarith
  have haT : a < T := by dsimp [a]; linarith
  have ha : a ∈ φ.openTimes := by
    have hmem : φ.times ∈ 𝓝 a := Filter.mem_of_superset (Ioo_mem_nhds hba haT)
      (fun r hr => φ.ordConnected_times.out hb T.2 (Ioo_subset_Icc_self hr))
    exact ⟨mem_of_mem_nhds hmem,mem_nhdsWithin_of_mem_nhds hmem⟩
  have hsub := φ.ordConnected_openTimes.out ha hT
  have hsub' : Ico a (T : ℝ) ⊆ φ.openTimes := Ico_subset_Icc_self.trans hsub
  have hv := localAdjointRow_regularPartHeatKernel hF hI hl φ p T haT hsub'
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hh := hv.eventually_potential_test_gt haT
    (φ.isRicciFlowOn.locallySmooth a ha.1 T T.2 haT.le) ψ hψ
  rw [← nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr haT)] at hh ⊢
  filter_upwards [hh,self_mem_nhdsWithin] with τ hloc hsz
  intro hs hτ s
  have hs' : (s : ℝ) ∈ Ico a (T : ℝ) := ⟨by change a ≤ (T : ℝ)-τ; linarith [hsz.2],
    sub_lt_self _ hτ⟩
  have hsx : s < x.time := sub_lt_self _ hτ
  have hd : (x.time : ℝ)-(s : ℝ) = τ := sub_sub_cancel ..
  have hbound := chart_potential_test_le hI hl φ x s (hsub' hs') hsx φ.dim τ ψ
  simp only [finrank_euclideanSpace_fin] at hloc
  change ψ.threshold < ∫ y, ψ.test (perelmanPotential φ.dim ((x.time : ℝ)-s)
    (fun w : F.Slice s => F.regularPartHeatKernel x ⟨s,w⟩) y) ∂F.kernel s x.time hsx.le x.point
  rw [hd]
  exact hloc.trans_le hbound

/-- At each intrinsically n-dimensional regular pole, two bounded tested
integrals force any prescribed strict lower bound below n/2 for the mean.
Both tests pass throughout some punctured backward time window. -/
theorem exists_regular_pole_two_test_window {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (x : F.SpaceTime)
    {n : ℕ} [NeZero n] (hx : F.HasLocalDimension x n) (V : ℝ)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < (n : ℝ) / 2) :
    ∃ A B : BoundedPotentialTest, DetectMeanBound.{v} A B V q ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : (x.time : ℝ)-τ ∈ I, ∀ hτ : 0 < τ,
        let s : I := ⟨(x.time : ℝ)-τ,hs⟩
        let h : s < x.time := sub_lt_self _ hτ
        A.threshold < intrinsicEarlierTest F n x s h A ∧
        B.threshold < intrinsicEarlierTest F n x s h B := by
  obtain ⟨φ,rfl,hφ,⟨p,T⟩,rfl⟩ := hx
  let E := EuclideanSpace ℝ (Fin φ.dim)
  obtain ⟨hi,heq⟩ := euclideanHeatProbability_mean_potential (E := E)
  have hmean : q < ∫ z : E, ‖z‖^2/4 ∂euclideanHeatProbability E := by
    rw [heq,show Module.finrank ℝ E = φ.dim from finrank_euclideanSpace_fin]
    exact hq
  obtain ⟨A,B,hA,hB,hAt,hBt,hforce⟩ := exists_two_bounded_potential_tests.{0,v}
    (euclideanHeatProbability E) (fun z : E => ‖z‖^2/4) hi V hmean
  have hT : (T : ℝ) ∈ φ.openTimes := ⟨T.2,hφ⟩
  refine ⟨A,B,⟨hA,hB hq₀,hforce⟩,?_⟩
  filter_upwards [eventually_regularChart_potential_test_gt hF hI hl φ p T hT A hAt,
    eventually_regularChart_potential_test_gt hF hI hl φ p T hT B hBt] with τ hu hv
  exact fun hs hτ => ⟨hu hs hτ,hv hs hτ⟩

end BryantBlueprint
