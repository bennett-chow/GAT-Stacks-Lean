import IndexTheory.Index.LocalMetricFrame
import IndexTheory.SpinCIndex.PulledTangentField

/-! A genuine local orthonormal tangent frame with changing model directions
on a positive ball in the SAME supplied chart. The chart, its inverse, and all
heat coefficients remain unchanged. No new SpinC lift or spinor frame is chosen. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProOrthonormalDirectionsConsumer
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extend the prescribed original metric coframe and pull its tangent fields
back through the SAME chart. The positive-ball restriction is an actual subset,
not a replacement of the chart or recursive coefficient functions. -/
theorem originalOrthonormalDirections_on_ball
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (hzero : (0 : E) ∈ Φ.source)
    (q₀ : Index.MetricTangentCoframe g (Φ 0))
    (hd : ∀ v : E, mfderiv 𝓘(ℝ, E) I Φ 0
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm v) =
        (q₀.toContinuousLinearEquiv g).symm v)
    (e : Fin (Module.finrank ℝ E) → E)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) :
    ∃ O : Set M, IsOpen O ∧ Φ 0 ∈ O ∧
      ∃ Y : Fin (Module.finrank ℝ E) → ∀ y : M, TangentSpace I y,
        (∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% (Y i)) O) ∧
        (∀ y ∈ O, ∀ i j, g.inner y (Y i y) (Y j y) = if i = j then 1 else 0) ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : E) r ⊆ Φ.source ∧
          (∀ v ∈ Metric.ball (0 : E) r, Φ v ∈ O) ∧
          (∀ i, ContDiffOn ℝ 2 (pulledTangentDirection Φ (Y i)) (Metric.ball 0 r)) ∧
          (∀ i, pulledTangentDirection Φ (Y i) 0 = e i) ∧
          (∀ v ∈ Metric.ball (0 : E) r, ∀ i,
            mfderiv 𝓘(ℝ, E) I Φ v
              ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) v).symm
                (pulledTangentDirection Φ (Y i) v)) = Y i (Φ v)) := by
  obtain ⟨O, hO, hpO, q, hq₀, hq⟩ := Index.exists_local_metricCoframe g (Φ 0) q₀
  let Y := fun i y => ((q y).toContinuousLinearEquiv g).symm (e i)
  have hY (i) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% (Y i)) O := hq (e i)
  have hΦ : ContinuousAt Φ 0 :=
    ((Φ.contMDiffOn 0 hzero).contMDiffAt (Φ.open_source.mem_nhds hzero)).continuousAt
  have hN : Φ.source ∩ Φ ⁻¹' O ∈ 𝓝 (0 : E) :=
    inter_mem (Φ.open_source.mem_nhds hzero) (hΦ.preimage_mem_nhds (hO.mem_nhds hpO))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsrc : Metric.ball (0 : E) r ⊆ Φ.source := fun v hv => (hball hv).1
  have him : ∀ v ∈ Metric.ball (0 : E) r, Φ v ∈ O := fun v hv => (hball hv).2
  refine ⟨O, hO, hpO, Y, hY, ?_, r, hr, hsrc, him, ?_, ?_, ?_⟩
  · intro y _ i j
    exact (Index.MetricTangentCoframe.inner_symm_continuousLinearEquiv g (q y) (e i) (e j)).trans
      (he i j)
  · intro i v hv
    exact (contDiffAt_pulledTangentDirection Φ (Y i) (hsrc hv)
      (((hY i).contMDiffAt (hO.mem_nhds (him v hv))).of_le (by simp))).contDiffWithinAt
  · intro i
    apply pulledTangentDirection_eq_of_image Φ (Y i) hzero (e i)
    change ((q (Φ 0)).toContinuousLinearEquiv g).symm (e i) = _
    rw [hq₀, hd]
  · intro v hv i
    exact mfderiv_pulledTangentDirection Φ (Y i) (hsrc hv)

#check @originalOrthonormalDirections_on_ball
#print axioms originalOrthonormalDirections_on_ball
end IndexTheory.SpinCIndex.ProOrthonormalDirectionsConsumer
