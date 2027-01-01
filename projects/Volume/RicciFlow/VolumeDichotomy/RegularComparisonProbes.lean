/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import RicciFlow.VolumeDichotomy.MovingCurvatureQuadratic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction

/-! # Testing actual scalar and curvature quantities at any regular chart point -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable {g : SmoothRiemannianMetric (𝓡 d) D} {p : D}
  {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set D → ℝ}

omit [SigmaCompactSpace N] in
/-- Scalar convergence follows from the metric two-jets on the chart. -/
theorem RegularSliceComparison.scalar_tendsto (c : RegularSliceComparison g p G ν m) :
    Tendsto (fun i => metricScalarAt (G (c.seq i)) (c.embed i ⟨p, c.contains⟩)) atTop
      (𝓝 (metricScalarAt (g.restrictOpen c.domain) ⟨p, c.contains⟩)) := by
  let x : c.domain := ⟨p, c.contains⟩
  let : SecondCountableTopology D := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin d)) D
  let : LocallyCompactSpace c.domain :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) c.domain
  let : SigmaCompactSpace c.domain := sigmaCompactSpace_of_locallyCompact_secondCountable
  simpa only [metricScalarAt_localPull] using
    ((c.metric {x} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt isCompact_singleton
      |>.tendsto_at (mem_singleton x))

omit [SigmaCompactSpace N] [SigmaCompactSpace D] in
/-- A finite bivector test in the smooth chart gives bounded tests on the
closed flows, and their full quadratic evaluations converge. -/
theorem RegularSliceComparison.exists_bounded_probes (c : RegularSliceComparison g p G ν m)
    {n : ℕ} (A : Fin n → ℝ) (v w : Fin n → TangentSpace (𝓡 d) (⟨p, c.contains⟩ : c.domain)) :
    let x : c.domain := ⟨p, c.contains⟩
    ∃ (V W : (i : ℕ) → Fin n → TangentSpace 𝓘(ℝ, E) (c.embed i x)) (B : ℝ),
      (∀ᶠ i in atTop, ∀ k, (G (c.seq i)).inner (c.embed i x) (V i k) (V i k) ≤ B ∧
        (G (c.seq i)).inner (c.embed i x) (W i k) (W i k) ≤ B) ∧
      Tendsto (fun i => algebraicCurvatureOperatorQuadraticEval
        (metricAlgebraicCurvatureTensorAt (G (c.seq i)) (c.embed i x)) A (V i) (W i)) atTop
        (𝓝 (algebraicCurvatureOperatorQuadraticEval
          (metricAlgebraicCurvatureTensorAt (g.restrictOpen c.domain) x) A v w)) := by
  intro x
  let e := fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) (c.embed i) x
  let g₀ := g.restrictOpen c.domain
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun k => max
    (g₀.inner x (v k) (v k)) (g₀.inner x (w k) (w k)))
  refine ⟨fun i k => e i (v k),fun i k => e i (w k),2*b,?_,?_⟩
  · filter_upwards [(c.metric {x} isCompact_singleton 0).eventually_quadratic_bounds
      isCompact_singleton zero_lt_one] with i hi
    intro k
    have hv := (hi x (mem_singleton x) (v k)).2
    have hw := (hi x (mem_singleton x) (w k)).2
    rw [localPullMetric_inner] at hv hw
    have hb' := hb (mem_range_self k)
    dsimp only [g₀] at hb'
    constructor
    · exact hv.trans (by linarith [(le_max_left ..).trans hb'])
    · exact hw.trans (by linarith [(le_max_right ..).trans hb'])
  · have h := moving_curvature_quadratic_tendsto (c.metric {x} isCompact_singleton 2)
      (k := id) tendsto_id A (fun _ => v) (fun _ => w) v w tendsto_const_nhds tendsto_const_nhds
    apply h.congr
    intro i
    change (∑ k, ∑ l, A k * A l * metricRm04StandardAt _ x (v k) (w k) (w l) (v l)) =
      ∑ k, ∑ l, A k * A l * metricRm04StandardAt _ _ _ _ _ _
    simp only [metricRm04StandardAt_localPullMetric,e,id_eq]

end RicciFlow.VolumeDichotomy

