/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticLengthRemoval
import RicciFlow.Topology.MetricSpace.DenseCompletionIsometry
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-!
# Connectedness and marked completion of an analytic complement

Finite actual intrinsic distances produce paths in the original open subtype.
The resulting native metric completion is canonically isometric to the ambient
intrinsic completion, extending the literal inclusion on every original point.
-/

open Set Manifold Bundle UniformSpace
open scoped ContDiff

namespace DifferentialGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The nonempty locally analytic complement is path connected in its original topology. -/
theorem pathConnectedSpace_of_locally_analytic_complement
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) [T2Space O] (hO : (O : Set M).Nonempty)
    (hlocal : ∀ c : M, ∃ (U : Set E), IsOpen U ∧
      extChartAt 𝓘(ℝ, E) c c ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) c).target ∧
      ∃ (n : ℕ) (f : Fin n → E → ℂ), (∀ i, AnalyticOnNhd ℂ (f i) U) ∧
        ∀ z ∈ U, (extChartAt 𝓘(ℝ, E) c).symm z ∈ O ↔ ∃ i, f i z ≠ 0) :
    PathConnectedSpace O := by
  obtain ⟨x, hx⟩ := hO
  refine ⟨⟨⟨x, hx⟩⟩, fun a b ↦ ?_⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hfin : riemannianEDistOf (g.restrictOpen O) a b < ⊤ := by
    rw [riemannianEDistOf_restrictOpen_eq_of_locally_analytic_complement g O hlocal a b]
    exact Manifold.riemannianEDist_lt_top (I := 𝓘(ℝ, E)) (a : M) (b : M)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : O → Type _) :=
    ⟨(g.restrictOpen O).toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, _⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) hfin
  exact ⟨Path.ofLine hγ.continuousOn hγ0 hγ1⟩

attribute [-instance] instPseudoEMetricSpaceSubtype Subtype.pseudoMetricSpace
  instUniformSpaceSubtype in
set_option backward.isDefEq.respectTransparency false in
/-- The actual intrinsic completions are isometrically equivalent by an extension
of the original inclusion; both metrics are the original native Riemannian metrics. -/
theorem exists_completion_isometryEquiv_analytic_complement
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) [T2Space O] (hO : (O : Set M).Nonempty)
    (hlocal : ∀ c : M, ∃ (U : Set E), IsOpen U ∧
      extChartAt 𝓘(ℝ, E) c c ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) c).target ∧
      ∃ (n : ℕ) (f : Fin n → E → ℂ), (∀ i, AnalyticOnNhd ℂ (f i) U) ∧
        ∀ z ∈ U, (extChartAt 𝓘(ℝ, E) c).symm z ∈ O ↔ ∃ i, f i z ≠ 0) :
    let : PathConnectedSpace O :=
      pathConnectedSpace_of_locally_analytic_complement g O hO hlocal
    letI : PreconnectedSpace O := inferInstance
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : PseudoMetricSpace O := (g.restrictOpen O).toPseudoMetricSpace
    ∃ e : Completion O ≃ᵢ Completion M,
      ∀ x : O, e (x : Completion O) = ((x : M) : Completion M) := by
  let : PathConnectedSpace O := pathConnectedSpace_of_locally_analytic_complement g O hO hlocal
  let : PreconnectedSpace O := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : PseudoMetricSpace O := (g.restrictOpen O).toPseudoMetricSpace
  have hf : Isometry (Subtype.val : O → M) := by
    intro a b
    exact (riemannianEDistOf_restrictOpen_eq_of_locally_analytic_complement g O hlocal a b).symm
  have hd : DenseRange (Subtype.val : O → M) := by
    have hdense := Manifold.dense_open_of_locally_analytic_complement (E := E) O hO hlocal
    exact hdense.denseRange_val
  exact hf.exists_completion_isometryEquiv hd

end DifferentialGeometry
