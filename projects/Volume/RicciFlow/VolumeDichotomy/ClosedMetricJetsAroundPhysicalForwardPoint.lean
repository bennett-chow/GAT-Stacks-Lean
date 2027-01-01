/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCommonForwardMapInPhysicalGauge
import RicciFlow.VolumeDichotomy.ClosedForwardMetricCoefficientsAfterGaugeChange
import RicciFlow.VolumeDichotomy.ClosedForwardGaugeOnOpenSlice
import DifferentialGeometry.Geometry.Metric.Convergence.OpenCover

/-! # The actual forward metric on a neighborhood of a physical core point -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Around each covered point there is one Euclidean gauge on the forward slice in which
all derivatives of the actual pulled-back metrics tend to those of the native metric. -/
theorem HasPhysicalRetractionGauge.exists_metric_chart_at_forward_point
    {d n : ℕ} (dimension : d = n) {M V N X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] [IsManifold (𝓡 n) ∞ V] [T2Space V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (e : V → X) (emb : Injective e) (b : M → V) (db : IsLocalDiffeomorph (𝓡 d) (𝓡 n) ∞ b)
    (π : ℕ → N → V) (a : ℕ → M → N) (da : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (a i))
    {p : M} (gauge : HasPhysicalRetractionGauge (d := d) (n := n) e (e ∘ b) π a p)
    (K : Set M) (hp : p ∈ interior K) (W : Opens V) (w : W) (point : b p = w.val)
    (Φ : ℕ → W → N) (dΦ : ∀ i, IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ (Φ i))
    (agree : ∀ᶠ i in atTop, ∀ y ∈ K, ∀ q : W, π i (a i y) = q → Φ i q = a i y)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 n) V)
    (metric : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (a i) (da i))
      (localPullMetric g b db) (localPullMetric g b db)) :
    ∃ (B : Opens (EuclideanSpace ℝ (Fin n))) (j : B → W) (J : EuclideanSpace ℝ (Fin n) → W),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j ∧ Injective j ∧ w ∈ range j ∧
      (∀ z : B, J z.val = j z) ∧ MapCInfConvergenceOnCompacts (B : Set _)
        (fun i => pullbackMetricCoefficients (localPullMetric (G i) (Φ i) (dΦ i)) J)
        (pullbackMetricCoefficients (g.restrictOpen W) J) := by
  subst n
  let c := extChartAtPartialDiffeomorph (𝓡 d) ∞ p
  obtain ⟨D,U,o,η,uOpen,cp,toD,toC,read,jets,tail⟩ :=
    gauge.common_forward_map_in_coordinates e emb b π a K hp W Φ agree
  have centered : D.symm (c p) = w.val :=
    (read _ cp).trans ((congrArg b (c.left_inv (mem_extChartAt_source p))).trans point)
  obtain ⟨B,j,J,z₀,inU,dj,inj,eq,value,sJ⟩ := closedForward_gauge_in_open_slice D uOpen toD cp
    W (centered.symm ▸ w.property)
  refine ⟨B,j,J,dj,inj,⟨⟨c p,z₀⟩,?_⟩,eq,?_⟩
  · apply Subtype.ext
    exact (congrArg Subtype.val (eq ⟨c p,z₀⟩)).symm.trans ((value _ z₀).trans centered)
  have jet : MapCInfConvergenceOnCompacts (B : Set _) η id :=
    fun T hT inc => jets T hT (inc.trans inU)
  have m := metric
  have shifted : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G (i+o)) (a (i+o))
      (da (i+o))) (localPullMetric g b db) (localPullMetric g b db) := by
    intro H hH k ε pos
    obtain ⟨q,hq⟩ := m H hH k ε pos
    exact ⟨q,fun i hi => hq (i+o) (hi.trans (Nat.le_add_right i o))⟩
  have cv := closedForward_metric_coefficients_after_actual_gauge_change
    (fun i => G (i+o)) (fun i => a (i+o)) (fun i => da (i+o)) _ shifted p B B.isOpen
    (inU.trans toC) η jet (fun i => Φ (i+o) ∘ J) (by
      filter_upwards [tail] with i hi
      exact ⟨hi.1.mono inU,hi.2.1.mono_left inU,fun z hz =>
        (hi.2.2 z (inU hz) (J z) (value z hz).symm).symm⟩)
  have checked := cv.congr B.isOpen (Φ' := fun i =>
    pullbackMetricCoefficients (localPullMetric (G (i+o)) (Φ (i+o)) (dΦ (i+o))) J)
    (Φ'inf := pullbackMetricCoefficients (g.restrictOpen W) J)
    (fun i z hz => closedForward_metric_coefficients_comp_local_diffeomorph _ _ _ J
      ((sJ.contMDiffAt (B.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))) (by
      intro z hz
      calc
        _ = pullbackMetricCoefficients g (fun y => (J y).val) z := by
          ext v v'
          rw [pullbackMetricCoefficients_apply,pullbackMetricCoefficients_apply,
            SmoothRiemannianMetric.restrictOpen_inner,mfderiv_subtypeVal_comp]
          rfl
        _ = pullbackMetricCoefficients g (b ∘ c.symm) z :=
          pullbackMetricCoefficients_eq_of_eventuallyEq g (Filter.eventuallyEq_of_mem
            (B.isOpen.mem_nhds hz) (fun y hy => (value y hy).trans (read y (inU hy))))
        _ = _ := closedPhysical_metric_coefficients_in_carrier_coordinates g b db p (toC (inU hz)))
  intro H hH inc k ε pos
  obtain ⟨q,hq⟩ := checked H hH inc k ε pos
  refine ⟨q+o,fun i hi => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_left o q) hi)
  simpa only [Nat.add_comm o l] using hq l (by omega)

end RicciFlow.VolumeDichotomy
