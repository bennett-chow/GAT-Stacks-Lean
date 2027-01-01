import IndexTheory.Index.LocalMetricFrame
import DifferentialGeometry.Topology.Manifold.SmoothOrientation
import DifferentialGeometry.Topology.Manifold.OrientationLinearVariation

/-! # Positive local metric frames for the existing smooth manifold orientation. -/

namespace IndexTheory.Index
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
set_option maxHeartbeats 1200000

set_option backward.isDefEq.respectTransparency false in
/-- Positivity of a locally smooth metric coframe relative to the actual
upstream smooth orientation persists on an open neighborhood. -/
theorem exists_open_metricCoframe_orientation_eq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : SmoothRiemannianMetric I M) (o : SmoothOrientation I M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M)
    {U : Set M} (hU : IsOpen U) (ha : a ∈ U)
    (hq : ∀ u : E, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    (hpos : (metricCoframeBasis b.toBasis g (q a)).orientation = o.val a) :
    ∃ W : Set M, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, (metricCoframeBasis b.toBasis g (q y)).orientation = o.val y := by
  let S := (chartAt H a).source
  let aS : S := ⟨a, mem_chart_source H a⟩
  let D (y : S) : E ≃L[ℝ] E := preferredChartTangentEquiv I a y.val y.property
  let A (y : S) : E ≃L[ℝ] E :=
    ((q y.val).toContinuousLinearEquiv g).symm.trans
      (D y)
  have hA : ContinuousAt (fun y : S => (A y : E →L[ℝ] E)) aS := by
    rw [continuousAt_clm_apply]
    intro u
    have hbase : a ∈ (trivializationAt E (TangentSpace I) a).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) a
    have hsec := ((hq u).contMDiffAt (hU.mem_nhds ha))
    have hc := ((contMDiffAt_section_iff_chartE I a
      (fun y => ((q y).toContinuousLinearEquiv g).symm u) hbase).mp hsec).continuousAt
    have heq : (fun y : S => (A y : E →L[ℝ] E) u) =
        (fun y : S => chartESectionRepr (I := I) a
          (fun z => ((q z).toContinuousLinearEquiv g).symm u) y.val) := by
      funext y
      simp only [A, D, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        chartESectionRepr,
        TangentBundle.continuousLinearMapAt_trivializationAt y.property]
      rfl
    rw [heq]
    exact hc.comp (continuous_subtype_val.continuousAt (x := aS))
  have hframe := orientation_map_eventually_eq A aS hA b.toBasis.orientation
  have hO := (o.property a).eventually_eq aS
  have hmap (y : S) :
      Orientation.map _ (preferredChartTangentEquiv I a y.val y.property).toLinearEquiv
        (metricCoframeBasis b.toBasis g (q y.val)).orientation =
      Orientation.map _ (A y).toLinearEquiv b.toBasis.orientation := by
    rw [← Module.Basis.orientation_map]
    rw [← Module.Basis.orientation_map]
    congr 1
  have hpositive : ∀ᶠ y : S in 𝓝 aS,
      (metricCoframeBasis b.toBasis g (q y.val)).orientation = o.val y.val := by
    filter_upwards [hframe, hO] with y hy ho
    apply (Orientation.map _ (preferredChartTangentEquiv I a y.val y.property).toLinearEquiv).injective
    rw [hmap]
    calc
      _ = Orientation.map _ (A aS).toLinearEquiv b.toBasis.orientation := hy
      _ = Orientation.map _ (preferredChartTangentEquiv I a aS.val aS.property).toLinearEquiv
          (o.val aS.val) := by rw [← hmap, hpos]
      _ = _ := ho.symm
  have hinU : ∀ᶠ y : S in 𝓝 aS, y.val ∈ U :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)
  obtain ⟨O, hOsub, hOopen, haO⟩ := mem_nhds_iff.mp (hpositive.and hinU)
  refine ⟨Subtype.val '' O, (chartAt H a).open_source.isOpenMap_subtype_val O hOopen,
    ⟨aS, haO, rfl⟩, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (hOsub hz).2
  · rintro y ⟨z, hz, rfl⟩
    exact (hOsub hz).1


/-- A prescribed positive metric coframe extends to a smooth positive local
coframe for the actual upstream manifold orientation. -/
theorem exists_local_positive_metricCoframe_prescribed
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : SmoothRiemannianMetric I M) (o : SmoothOrientation I M)
    (a : M) (q₀ : MetricTangentCoframe g a)
    (hpos : (metricCoframeBasis b.toBasis g q₀).orientation = o.val a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      q a = q₀ ∧
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      ∀ y ∈ U, (metricCoframeBasis b.toBasis g (q y)).orientation = o.val y := by
  obtain ⟨U, hU, ha, q, hqa, hq⟩ := exists_local_metricCoframe g a q₀
  have hpos' : (metricCoframeBasis b.toBasis g (q a)).orientation = o.val a := by
    rw [hqa]
    exact hpos
  obtain ⟨W, hW, haW, hWU, hpositive⟩ :=
    exists_open_metricCoframe_orientation_eq b g o q a hU ha hq hpos'
  exact ⟨W, hW, haW, q, hqa, fun u => (hq u).mono hWU, hpositive⟩

/-- Every point of a positive-dimensional oriented Riemannian manifold admits
a smooth local metric coframe with the prescribed manifold orientation. -/
theorem exists_local_positive_metricCoframe
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (hn : 0 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M) (o : SmoothOrientation I M) (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      ∀ y ∈ U, (metricCoframeBasis b.toBasis g (q y)).orientation = o.val y := by
  let : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨U, hU, ha, q, _, hq, hpositive⟩ :=
    exists_local_positive_metricCoframe_prescribed b g o a
      (positiveMetricTangentCoframe b g a (o.val a))
      (positiveMetricTangentCoframe_orientation b g a (o.val a))
  exact ⟨U, hU, ha, q, hq, hpositive⟩

end
end IndexTheory.Index
