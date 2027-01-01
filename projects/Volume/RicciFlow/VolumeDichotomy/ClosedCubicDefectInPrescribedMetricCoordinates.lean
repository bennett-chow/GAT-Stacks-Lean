/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MetricRegularPointLipschitzChart
import Mathlib.Topology.MetricSpace.Thickening

/-! # A compact cubic defect in the coordinates of the prescribed metric witness -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2

/-- Localize the Lipschitz-image tube estimate in the actual chart of a given
Riemannian metric witness. The compact Euclidean deletion agrees with the original
closed bad set throughout a neighborhood of the chosen point. -/
theorem cubic_defect_in_prescribed_metric_coordinates {X : Type*} [MetricSpace X] (o : X)
    (bad : Set X) (closed : IsClosed bad)
    (tubes : ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
      LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
        volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
        volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ C * r ^ 3)
    (M : PointedRiemannianManifold (𝓡 4)) (j : M.M → X) (hj : Topology.IsOpenEmbedding j)
    (p : M.M) (metric : ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) :
    let c := chartAt (EuclideanSpace ℝ (Fin 4)) p
    ∃ K : Set M.M, IsCompact K ∧ p ∈ interior K ∧ K ⊆ c.source ∧
      ∃ S : Set (EuclideanSpace ℝ (Fin 4)), IsCompact S ∧
        (∀ y ∈ K, c y ∈ S ↔ j y ∈ bad) ∧
        ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
          volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3 := by
  intro c
  let : Nonempty M.M := ⟨p⟩
  let : LocallyCompactSpace M.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) M.M
  let e := hj.toOpenPartialHomeomorph j
  let f := c ∘ e.symm
  have back (a : M.M) : f (j a) = c a := congrArg c (hj.toOpenPartialHomeomorph_left_inv j (x := a))
  obtain ⟨k,hk⟩ := exists_nat_gt (dist (j p) o)
  obtain ⟨B,hB,iso⟩ := metric
  obtain ⟨L,A,hA,lip⟩ := exists_local_riemannian_lipschitz_to_model M.metric
    (contMDiffAt_extChartAt (I := 𝓡 4) (x := p) (n := 1))
  have near : (A ∩ B) ∩ (c.source ∩ j ⁻¹' ball o (k : ℝ)) ∈ 𝓝 p :=
    inter_mem (inter_mem hA hB) (inter_mem (c.open_source.mem_nhds (mem_chart_source _ p))
      ((isOpen_ball.preimage hj.continuous).mem_nhds hk))
  obtain ⟨O,inc,op,hp⟩ := mem_nhds_iff.mp near
  obtain ⟨K,cp,mid,inO⟩ := exists_compact_subset op hp
  have sub := inO.trans inc
  have chart : K ⊆ c.source := fun _ h => (sub h).2.1
  let S := c '' (K ∩ j ⁻¹' bad)
  have cpS : IsCompact S := (cp.inter_right (closed.preimage hj.continuous)).image_of_continuousOn
    (c.continuousOn.mono (inter_subset_left.trans chart))
  have lipF : LipschitzOnWith L f (j '' K) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [back,back,iso a (sub ha).1.2 b (sub hb).1.2]
    exact lip a (sub ha).1.1 b (sub hb).1.1
  have same : f '' ((closedBall o (k : ℝ) ∩ bad) ∩ j '' K) = S := by
    ext z
    constructor
    · rintro ⟨_,⟨ha,⟨y,hy,rfl⟩⟩,rfl⟩
      exact ⟨y,⟨hy,ha.2⟩,(back y).symm⟩
    · rintro ⟨y,⟨hy,bybad⟩,rfl⟩
      exact ⟨j y,⟨⟨ball_subset_closedBall (sub hy).2.2,bybad⟩,
        mem_image_of_mem j hy⟩,back y⟩
  refine ⟨K,cp,mid,chart,S,cpS,?_,?_⟩
  · intro y hy
    exact ⟨fun ⟨z,hz,eq⟩ => c.injOn (chart hz.1) (chart hy) eq ▸ hz.2,
      fun hz => ⟨y,⟨hy,hz⟩,rfl⟩⟩
  · simpa only [same] using tubes k (j '' K) f L lipF

end RicciFlow.VolumeDichotomy
