import IndexTheory.Topology.FinitePositiveBallCharts
import IndexTheory.Topology.OpenDiffeomorphAmbientOrientation
import IndexTheory.Topology.ModelOrientation

/-! # Disjoint buffered balls in prescribed positive open coordinate maps -/
noncomputable section
open Set Metric Manifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Topology
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
local notation "En" => EuclideanSpace ℝ (Fin n)

/-- Prescribed positive open coordinate maps at finitely many distinct points
produce disjoint buffered ball charts with their original coordinate values.
Their radii may be bounded arbitrarily and their buffers lie in prescribed neighborhoods. -/
theorem exists_pairwise_disjoint_positive_ballCharts_of_open_charts
    {A : Type*} [Finite A] (p : A → M) (hp : Function.Injective p)
    (U : A → Opens En) (h0 : ∀ a, (0 : En) ∈ U a) (V : A → Opens M)
    (Φ : (a : A) → U a ≃ₘ⟮𝓡 n,I⟯ V a)
    (hcenter : ∀ a, (Φ a ⟨0,h0 a⟩).val = p a)
    (oE : Orientation ℝ En (Fin n)) (o : ManifoldOrientation I M n)
    (hΦ : ∀ a, (Φ a).preservesOrientation
      ((ManifoldOrientation.modelSpace oE (by simp)).restrictOpen (U a)) (o.restrictOpen (V a)))
    (R : A → ℝ) (hR : ∀ a, 0 < R a)
    (W : A → Set M) (hW : ∀ a, W a ∈ 𝓝 (p a)) :
    ∃ r : A → ℝ, (∀ a, 0 < r a ∧ r a < R a) ∧
    ∃ b : A → BallChart n I M,
      (∀ a x (hx : r a • x ∈ U a), (b a).chart x = (Φ a ⟨r a • x,hx⟩).val) ∧
      (∀ a, (b a).chart 0 = p a) ∧
      (∀ a, (b a).chart '' closedBall (0 : En) 2 ⊆ W a) ∧
      Pairwise (fun a d : A => Disjoint
        ((b a).chart '' closedBall (0 : En) 2)
        ((b d).chart '' closedBall (0 : En) 2)) ∧
      ∀ a x (hx : x ∈ (b a).chart.source), Orientation.map (Fin n)
        (((b a).chart.isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv oE = o.orientation ((b a).chart x) := by
  let c := fun a => (Φ a).toAmbientPartialDiffeomorph ⟨⟨0,h0 a⟩⟩
  have hsource (a : A) : (0 : En) ∈ (c a).source := by
    rw [Diffeomorph.toAmbientPartialDiffeomorph_source]
    exact h0 a
  have hc0 (a : A) : c a 0 = p a :=
    ((Φ a).toAmbientPartialDiffeomorph_apply ⟨⟨0,h0 a⟩⟩ ⟨0,h0 a⟩).trans (hcenter a)
  have hc (a : A) (x : En) (hx : x ∈ (c a).source) : Orientation.map (Fin n)
      (((c a).isLocalDiffeomorphAt (𝓡 n) I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        oE = o.orientation (c a x) := by
    have hxU : x ∈ U a := by
      rw [Diffeomorph.toAmbientPartialDiffeomorph_source] at hx
      exact hx
    exact (Φ a).toAmbientPartialDiffeomorph_preservesOrientation ⟨⟨0,h0 a⟩⟩
      (ManifoldOrientation.modelSpace oE (by simp)) o (hΦ a) ⟨x,hxU⟩
  obtain ⟨r,hr,b,hb,hbzero,hsub,hdis,hpos⟩ :=
    exists_pairwise_disjoint_positive_ballCharts_of_injective p hp c hsource hc0 oE o hc R hR W hW
  refine ⟨r,hr,b,?_,hbzero,hsub,hdis,hpos⟩
  intro a x hx
  rw [hb]
  exact (Φ a).toAmbientPartialDiffeomorph_apply ⟨⟨0,h0 a⟩⟩ ⟨r a • x,hx⟩

end DifferentialGeometry.Topology
