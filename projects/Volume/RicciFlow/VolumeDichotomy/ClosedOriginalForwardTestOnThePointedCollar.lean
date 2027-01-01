/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData
import RicciFlow.VolumeDichotomy.ClosedActualForwardHeatThroughTheModelDefect
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonHeatChartTests
import RicciFlow.VolumeDichotomy.ClosedPointedLocalSolitonCoordinates

/-! # The bounded forward kernel test on the pointed physical collar -/

noncomputable section
open Set Filter Function Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Starting with the differential equation for the actual transition only on
the regular part, produce the entire forward test at the original chart
consumer, for arbitrary bounded continuous initial data and closed subslabs. -/
theorem original_forward_test_on_pointed_soliton_collar
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (o : X) (bad : Set X) (closed : IsClosed bad)
    (tubes : HasCubicCoordinateTubeBound o bad) (inc : Ioo (-2 : ℝ) (-1) ⊆ I)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (pot : X → ℝ) (smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j)) :
    let P := LocalSoliton.pointedLocalSolitonChart M j pot smooth
    let K := Ioo (-2 : ℝ) (-1) ∩ Metric.ball (-1 : ℝ) P.δ
    let time (t : K) : I := ⟨t,inc t.2.1⟩
    let g := M.metric
    ∀ (s c d : K) (sc : s < c) (cd : c ≤ d) (v : F.Slice (time s) → ℝ),
      Continuous v → (∃ B : ℝ, ∀ y, |v y| ≤ B) →
      let u := solitonForwardTransition A j (time s) v
      (∀ t ∈ Ioo (s : ℝ) (-1), ∀ x, j x ∉ bad →
        ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry u) (t,x) ∧
          HasDerivAt (fun r => u r x) ((-t)⁻¹ * (laplacian (LeviCivita g) g (u t) x -
            g.inner x (gradientFun g (u t) x) (gradientFun g (pot ∘ j) x))) t) →
      ∃ w : ℝ → P.U → ℝ, IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily P.metric) w ∧
        ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d) (x : P.U),
          w t x = ∫ y, v y ∂F.kernel (time s) (time t) (sc.le.trans ht.1)
            (A.phiInv (time t) (j (P.flow t x))) := by
  intro P K time g s c d sc cd v cv bound u regular
  obtain ⟨B,bound⟩ := bound
  let J := Ioo (s : ℝ) (-1)
  have sub : J ⊆ I := fun _ ht => inc ⟨s.2.1.1.trans ht.1,ht.2⟩
  have values (t : ℝ) (ht : t ∈ J) (x : M.M) :
      u t x = ∫ y, v y ∂F.kernel (time s) ⟨t,sub ht⟩ ht.1.le
        (A.phiInv ⟨t,sub ht⟩ (j x)) := by
    have ok : t ∈ I ∧ ((time s : I) : ℝ) < t := ⟨sub ht,ht.1⟩
    simp only [u,solitonForwardTransition,dite_eq_left ok]
  have all := original_forward_transition_across_model_defect A o bad closed tubes M j hj
    distances ⟨pot ∘ j,smooth⟩ (time s) v cv.measurable B
    (by simpa only [Real.norm_eq_abs] using bound)
    (J := J) isOpen_Ioo sub (fun _ ht => ht.1) u values regular
  have slab : Icc (c : ℝ) d ⊆ J := fun _ ht =>
    ⟨(show (s : ℝ) < c from sc).trans_le ht.1,ht.2.trans_lt d.2.1.2⟩
  have collar : Icc (c : ℝ) d ⊆ Metric.ball (-1 : ℝ) P.δ := by
    intro t ht
    have hc := c.2.2
    have hd := d.2.2
    rw [Real.ball_eq_Ioo] at hc hd ⊢
    exact ⟨hc.1.trans_le ht.1,ht.2.trans_lt hd.2⟩
  refine ⟨fun t x => u t (P.flow t x),P.forward_heat_on_slab u J isOpen_Ioo
    (fun z hz => (all z.1 hz.1 z.2).1.contMDiffWithinAt) (fun t ht x => (all t ht x).2)
    c d cd slab collar,?_⟩
  exact fun t ht x => values t (slab ht) (P.flow t x)

end RicciFlow.VolumeDichotomy
