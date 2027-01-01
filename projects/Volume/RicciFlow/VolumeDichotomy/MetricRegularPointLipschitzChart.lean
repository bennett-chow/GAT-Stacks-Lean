/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentMetricRegularity
import RicciFlow.VolumeDichotomy.SignedManifoldGapLipschitz

/-! # Euclidean coordinate neighborhoods of metric-regular points -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- The local Riemannian distance in the definition of metric regularity gives a true
Euclidean coordinate chart whose coordinate function is Lipschitz for the ambient distance. -/
theorem IsMetricRegularPoint.exists_lipschitz_coordinate_chart {X : Type*} [MetricSpace X]
    {x : X} {n : ℕ} (regular : IsMetricRegularPoint n x) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧
      ∃ L : ℝ≥0, LipschitzOnWith L e e.source := by
  obtain ⟨P,φ,embedding,rfl,distances⟩ := regular
  let V := EuclideanSpace ℝ (Fin n)
  let p := P.basepoint
  let : Nonempty P.M := ⟨p⟩
  let j := embedding.toOpenPartialHomeomorph φ
  let c := chartAt V p
  let e := j.symm.trans c
  obtain ⟨B,nb,equal⟩ := distances p
  obtain ⟨L,A,na,lip⟩ := exists_local_riemannian_lipschitz_to_model P.metric
    (contMDiffAt_extChartAt (I := 𝓡 n) (x := p) (n := 1))
  obtain ⟨U,sub,op,hp⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem na nb) (c.open_source.mem_nhds (mem_chart_source V p)))
  let U' := φ '' U
  have openU : IsOpen U' := embedding.isOpenMap U op
  have inv (a : P.M) : j.symm (φ a) = a := embedding.toOpenPartialHomeomorph_left_inv φ
  refine ⟨e.restrOpen U' openU,⟨⟨?_,?_⟩,mem_image_of_mem φ hp⟩,L,?_⟩
  · change φ p ∈ j.target
    rw [show j.target = range φ from embedding.toOpenPartialHomeomorph_target φ]
    exact mem_range_self p
  · change j.symm (φ p) ∈ c.source
    rw [inv]
    exact (sub hp).2
  rintro _ ha _ hb
  obtain ⟨a,aU,rfl⟩ := ha.2
  obtain ⟨b,bU,rfl⟩ := hb.2
  change edist (c (j.symm (φ a))) (c (j.symm (φ b))) ≤ L * edist (φ a) (φ b)
  rw [inv,inv,equal a (sub aU).1.2 b (sub bU).1.2]
  exact lip a (sub aU).1.1 b (sub bU).1.1

end RicciFlow.VolumeDichotomy
