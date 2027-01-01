/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductRescaling
import RicciFlow.VolumeDichotomy.TangentSingularLine
import RicciFlow.VolumeDichotomy.CenteredFlowChart

/-! # Intrinsic metric regularity of the negative slice of a tangent soliton

This is the definition preceding the singular-space definition in §2.5 of
Bamler III. The comparison uses the Riemannian length distance on the actual
manifold and the metric distance on the candidate slice.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open MeasureTheory Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A local Riemannian manifold model at `x`. Its chart maps onto an open
neighborhood and locally preserves the metric length distance. -/
def IsMetricRegularPoint (n : ℕ) {X : Type u} [MetricSpace X] (x : X) : Prop :=
  ∃ (P : PointedRiemannianManifold.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (φ : P.M → X), Topology.IsOpenEmbedding φ ∧ φ P.basepoint = x ∧
      ∀ p : P.M, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
        edist (φ a) (φ b) = riemannianEDistOf P.metric a b

/-- Metric regularity depends only on the isometry class of the pointed slice. -/
theorem IsMetricRegularPoint.map {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {x : X} {n : ℕ} (hx : IsMetricRegularPoint n x) (e : X ≃ᵢ Y) :
    IsMetricRegularPoint n (e x) := by
  obtain ⟨P,φ,hφ,hp,hiso⟩ := hx
  refine ⟨P,e ∘ φ,e.toHomeomorph.isOpenEmbedding.comp hφ,congrArg e hp,?_⟩
  intro p
  obtain ⟨U,hU,h⟩ := hiso p
  exact ⟨U,hU,fun a ha b hb => (e.edist_eq _ _).trans (h a ha b hb)⟩

theorem metricRegularPoint_isometry_iff {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (n : ℕ) (e : X ≃ᵢ Y) (x : X) : IsMetricRegularPoint n (e x) ↔ IsMetricRegularPoint n x :=
  ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩

/-- For the actual intrinsic singular set of a product, translation invariance is
proved. Countably many local Minkowski covers of exponent below one therefore
force every point on that slice to have a smooth manifold neighborhood. -/
theorem metricRegular_everywhere_of_product_covers
    {Y : Type u} [MetricSpace Y] (n : ℕ) (A : ℕ → Set (WithLp 2 (Y × ℝ)))
    (hex : {z | ¬ IsMetricRegularPoint n z} ⊆ ⋃ k, A k)
    (hcover : ∀ k, ∃ C d : ℝ, d < 1 ∧ ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ ∃ Z : ℕ → Finset (WithLp 2 (Y × ℝ)),
        (∀ j, A k ⊆ ⋃ z ∈ Z j, closedBall z (r j)) ∧
          ∀ j, ((Z j).card : ℝ) ≤ C * (r j) ^ (-d)) :
    ∀ z : WithLp 2 (Y × ℝ), IsMetricRegularPoint n z := by
  let S : Set (WithLp 2 (Y × ℝ)) := {z | ¬ IsMetricRegularPoint n z}
  have ht (z : WithLp 2 (Y × ℝ)) (hz : z ∈ S) (t : ℝ) :
      WithLp.toLp 2 (z.ofLp.1,t) ∈ S := by
    let e := tangentWithLpProdIsometryEquiv (IsometryEquiv.refl Y)
      (IsometryEquiv.addRight (t - z.ofLp.2))
    have he : e z = WithLp.toLp 2 (z.ofLp.1,t) := by
      apply (WithLp.equiv 2 (Y × ℝ)).injective
      change (z.ofLp.1, z.ofLp.2 + (t - z.ofLp.2)) = _
      rw [add_sub_cancel]
      rfl
    rw [← he]
    exact fun hh => hz ((metricRegularPoint_isometry_iff n e z).mp hh)
  have hempty : S = ∅ := tangent_singular_set_empty_of_product_covers A hex
    (fun z hz t _ => ht z hz t) hcover
  intro z
  by_contra hz
  exact Set.notMem_empty z (hempty ▸ (show z ∈ S from hz))

end RicciFlow.VolumeDichotomy
