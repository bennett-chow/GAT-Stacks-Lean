/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartCoordinates
import RicciFlow.VolumeDichotomy.TangentMetricRegularity

/-! # The smooth metric model at a metric-regular point agrees with all actual slice charts -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {d : ℕ} (P : PointedRiemannianManifold.{u, 0, 0} (𝓡 d)) : Nonempty P.M :=
  ⟨P.basepoint⟩

/-- One smooth metric witness at a metric-regular point supplies the correct
pullback inner product on every overlapping regular chart of the same dimension.
The overlap map is the inverse of the witness embedding applied to the native
slice embedding. This comparison is at a single time. -/
theorem IsMetricRegularPoint.exists_model_agreeing_with_regular_slice_charts
    {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {n : ℕ} (hn : 0 < n)
    {x : F.Slice t} (regular : IsMetricRegularPoint n x) :
    ∃ (P : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (j : P.M → F.Slice t),
      ∃ hj : Topology.IsOpenEmbedding j, j P.basepoint = x ∧
        (∀ p : P.M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          edist (j a) (j b) = riemannianEDistOf P.metric a b) ∧
        ∀ (φ : F.RegularChart) (ht : (t : ℝ) ∈ φ.times), φ.dim = n →
          let e := φ.slice ⟨t,ht⟩
          let U := e ⁻¹' range j
          let k := (hj.toOpenPartialHomeomorph j).symm ∘ e
          IsOpen U ∧ IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 n) ∞ k U ∧
            ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) y,
              P.metric.inner (k y) (mfderiv (𝓡 φ.dim) (𝓡 n) k y v)
                (mfderiv (𝓡 φ.dim) (𝓡 n) k y w) = (φ.metric t).inner y v w := by
  obtain ⟨P,j,hj,base,distances⟩ := regular
  refine ⟨P,j,hj,base,distances,?_⟩
  intro φ ht dim e U k
  let H := hj.toOpenPartialHomeomorph j
  have target : H.target = range j := hj.toOpenPartialHomeomorph_target j
  have econt : Continuous e := φ.continuous_slice _
  have op : IsOpen U := hj.isOpen_range.preimage econt
  have localEq (y : φ.Carrier) (hy : y ∈ U) :
      ∃ B ∈ 𝓝 y, ∀ a ∈ B, ∀ b ∈ B,
        riemannianEDistOf P.metric (k a) (k b) = riemannianEDistOf (φ.metric t) a b := by
    have inTarget : e y ∈ H.target := target.symm ▸ (show e y ∈ range j from hy)
    have kc : ContinuousAt k y := (H.symm.continuousAt inTarget).comp econt.continuousAt
    obtain ⟨V,nb,eqn⟩ := distances (k y)
    obtain ⟨D,near,sliceEq⟩ := φ.localIsometry ⟨t,ht⟩ y
    refine ⟨U ∩ D ∩ k ⁻¹' V,inter_mem (inter_mem (op.mem_nhds hy) near) (kc nb),?_⟩
    have back (z : φ.Carrier) (hz : z ∈ U) : j (k z) = e z :=
      H.right_inv (target.symm ▸ (show e z ∈ range j from hz))
    intro a ha b hb
    rw [← eqn _ ha.2 _ hb.2,back _ ha.1.1,back _ hb.1.1]
    exact sliceEq a ha.1.2 b hb.1.2
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin,dim]; exact hn.ne'⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
  refine ⟨op,isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (φ.metric t) P.metric
    (by simpa only [finrank_euclideanSpace_fin] using dim) op localEq,?_⟩
  exact (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
    (φ.metric t) P.metric localEq).2

end RicciFlow.VolumeDichotomy
