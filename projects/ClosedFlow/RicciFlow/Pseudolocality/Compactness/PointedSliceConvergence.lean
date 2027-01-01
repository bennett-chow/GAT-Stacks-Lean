/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedMetric
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback

/-! # The original pointed metric sequence on each fixed exhaustion domain -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

namespace ClosedPointedFlowLimit

/-- The original pointed maps on a different actual time slice. Only the
source and limit metrics change; manifolds, domains, maps and indices remain the same. -/
def sliceMaps (L : ClosedPointedFlowLimit X g T hT) (t : ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    PointedRiemannianConvergenceMaps
      ({ obj := fun i => { X.obj i with metric := g i t } } : PointedRiemannianSeq I)
      ({ L.space with metric := L.flow t } : PointedRiemannianManifold I)
      (fun n => L.subseq (φ n)) where
  partialDiffeomorph := fun n => L.maps.partialDiffeomorph (φ n)
  source_exhausts := L.maps.source_exhausts.comp_subseq hφ
  base_mem := fun n => L.maps.base_mem (φ n)
  basepoint_map := fun n => L.maps.basepoint_map (φ n)

omit [I.Boundaryless] in
/-- Every fixed compact set lies in one member of the same original nested
open exhaustion. The empty compact set is included. -/
theorem exists_domain_containing_compact (L : ClosedPointedFlowLimit X g T hT)
    {K : Set L.space.M} (hK : IsCompact K) : ∃ k, K ⊆ L.domain k := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun k => (L.domain k : Set L.space.M))
    (fun k => (L.domain k).isOpen) (fun x _hx => by
      obtain ⟨k, hk⟩ := L.covers x
      exact mem_iUnion.mpr ⟨k, hk⟩)
  refine ⟨s.sup id, ?_⟩
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hs hx)
  exact L.monotone (Finset.le_sup (f := id) hk) hxk

omit [I.Boundaryless] in
/-- The original closed-time metric convergence gives canonical pointed
metric convergence on each actual slice, with exactly the original maps and
subsequence. No new geometric extraction occurs. -/
theorem exists_slice_metric_convergence (L : ClosedPointedFlowLimit X g T hT)
    {t : ℝ} (ht : t ∈ Icc (-T) 0) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ C : MetricConvergenceData (L.sliceMaps t φ hφ),
      (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData (L.sliceMaps t φ hφ) n) ∧
      (∀ n, (C.domain n).referenceMetric = (C.domain n).limitMetric) := by
  obtain ⟨C, hC⟩ := exists_canonicalMetricConvergenceData_of_local_pullback
    (L.sliceMaps t φ hφ) (by
      intro K hK
      obtain ⟨k, hk⟩ := L.exists_domain_containing_compact hK
      refine ⟨L.domain k, hk, fun n => L.localMetric k (φ n) t, ?_, ?_⟩
      · have hconv : MetricCInfConvergenceOnCompacts (fun n => L.localMetric k (φ n) t)
            ((L.flow t).restrictOpen (L.domain k))
            (L.space.metric.restrictOpen (L.domain k)) := by
          intro A hA p ε hε
          obtain ⟨N, hN⟩ := L.localMetric_converges k A hA p hε
          exact ⟨N, fun n hn => hN (φ n) (hn.trans (hφ.id_le n)) t ht⟩
        exact hconv.change_reference ((L.flow t).restrictOpen (L.domain k))
      · filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (L.tail k))] with n hn
        refine ⟨L.in_source k (φ n) hn, ?_⟩
        intro x v w
        rw [L.localMetric_eq_pullback k (φ n) hn t, localPullMetric_inner]
        have heq : L.localMap k (φ n) hn = fun y : L.domain k => L.maps.map (φ n) y.val := by
          funext y
          exact L.localMap_eq k (φ n) hn y
        rw [heq]
        have hval : MDifferentiableAt I I (fun y : L.domain k => y.val) x :=
          (contMDiff_subtype_val (I := I) (U := L.domain k) (n := ∞)).mdifferentiable
            (by simp) x
        have hmap : MDifferentiableAt I I (L.maps.map (φ n)) x.val :=
          (L.maps.partialDiffeomorph (φ n)).mdifferentiableAt (by simp)
            (L.in_source k (φ n) hn x.property)
        have hd (z : TangentSpace I x) :
            mfderiv I I (fun y : L.domain k => L.maps.map (φ n) y.val) x z =
              mfderiv I I (L.maps.map (φ n)) x.val z :=
          (mfderiv_comp_apply x hmap hval z).trans
            (congrArg (mfderiv I I (L.maps.map (φ n)) x.val)
              (mfderiv_subtype_val_apply (I := I) (L.domain k) x z))
        rw [hd v, hd w]
        rfl)
  refine ⟨C, hC, ?_⟩
  intro n
  rw [hC n]
  rfl

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
