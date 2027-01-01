/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Convergence along increasing native finite vector cores

The projections and coefficients are the existing canonical completed tensor L2 constructions.
Density of the union of their actual ranges is an explicit input. The finite reversed evolutions
have common input norm bounds and converging initial reconstructions; no weak PDE limit is asserted.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)]
  [∀ n, FiniteDimensional ℝ (V n)]

variable (g : SmoothRiemannianMetric I M)
  (J : ∀ n, V n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))

/-- A larger actual trial range fixes every vector represented in a smaller one. -/
theorem vectorL2Projection_on_range_of_le {i j : ℕ}
    (hij : (vectorCoreToL2 g (J i) (hJ i)).range ≤
      (vectorCoreToL2 g (J j) (hJ j)).range) (v : V i) :
    vectorL2Projection g (J j) (hJ j) (vectorCoreToL2 g (J i) (hJ i) v) =
      vectorCoreToL2 g (J i) (hJ i) v :=
  Submodule.starProjection_eq_self_iff.mpr (hij ⟨v, rfl⟩)

/-- Nested actual core projections compose in either order to the smaller projection. -/
theorem vectorL2Projection_nested {i j : ℕ}
    (hij : (vectorCoreToL2 g (J i) (hJ i)).range ≤
      (vectorCoreToL2 g (J j) (hJ j)).range) (u : TensorL2 1 0 g) :
    vectorL2Projection g (J j) (hJ j) (vectorL2Projection g (J i) (hJ i) u) =
        vectorL2Projection g (J i) (hJ i) u ∧
      vectorL2Projection g (J i) (hJ i) (vectorL2Projection g (J j) (hJ j) u) =
        vectorL2Projection g (J i) (hJ i) u := by
  constructor
  · exact Submodule.starProjection_eq_self_iff.mpr
      (hij ((vectorCoreToL2 g (J i) (hJ i)).range.starProjection_apply_mem u))
  · exact congrArg (fun f : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => f u)
      (Submodule.starProjection_comp_starProjection_of_le hij)

/-- Enlarging the actual native trial range cannot increase the residual norm. -/
theorem norm_sub_vectorL2Projection_le_of_le {i j : ℕ}
    (hij : (vectorCoreToL2 g (J i) (hJ i)).range ≤
      (vectorCoreToL2 g (J j) (hJ j)).range) (u : TensorL2 1 0 g) :
    ‖u - vectorL2Projection g (J j) (hJ j) u‖ ≤
      ‖u - vectorL2Projection g (J i) (hJ i) u‖ := by
  rw [vectorL2Projection, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨vectorL2Projection g (J i) (hJ i) u,
      hij ((vectorCoreToL2 g (J i) (hJ i)).range.starProjection_apply_mem u)⟩ :
      (vectorCoreToL2 g (J j) (hJ j)).range)

/-- Canonical projections converge strongly when their increasing actual ranges have dense union. -/
theorem vectorL2Projection_tendsto
    (hnest : ∀ n, (vectorCoreToL2 g (J n) (hJ n)).range ≤
      (vectorCoreToL2 g (J (n + 1)) (hJ (n + 1))).range)
    (hdense : Dense (⋃ n, ((vectorCoreToL2 g (J n) (hJ n)).range : Set (TensorL2 1 0 g))))
    (u : TensorL2 1 0 g) :
    Tendsto (fun n => vectorL2Projection g (J n) (hJ n) u) atTop (𝓝 u) := by
  let R := fun n => (vectorCoreToL2 g (J n) (hJ n)).range
  have hd : Dense ((⨆ n, R n : Submodule ℝ (TensorL2 1 0 g)) : Set (TensorL2 1 0 g)) := by
    apply Dense.mono _ hdense
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (le_iSup R n) hn
  have hc := Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  exact Submodule.starProjection_tendsto_self R (monotone_nat_of_le_succ hnest) u (by rw [hc])

/-- Residual norms of the actual canonical projections tend to zero. -/
theorem norm_sub_vectorL2Projection_tendsto_zero
    (hnest : ∀ n, (vectorCoreToL2 g (J n) (hJ n)).range ≤
      (vectorCoreToL2 g (J (n + 1)) (hJ (n + 1))).range)
    (hdense : Dense (⋃ n, ((vectorCoreToL2 g (J n) (hJ n)).range : Set (TensorL2 1 0 g))))
    (u : TensorL2 1 0 g) :
    Tendsto (fun n => ‖u - vectorL2Projection g (J n) (hJ n) u‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).sub
      (vectorL2Projection_tendsto g J hJ hnest hdense u)).norm

/-- Projected physical masses converge to the squared native norm of the completed input. -/
theorem vectorL2ProjectionCoeff_mass_tendsto (hJi : ∀ n, Function.Injective (J n))
    (hnest : ∀ n, (vectorCoreToL2 g (J n) (hJ n)).range ≤
      (vectorCoreToL2 g (J (n + 1)) (hJ (n + 1))).range)
    (hdense : Dense (⋃ n, ((vectorCoreToL2 g (J n) (hJ n)).range : Set (TensorL2 1 0 g))))
    (u : TensorL2 1 0 g) :
    Tendsto (fun n => vectorGalerkinMass g (J n) (hJ n)
      (vectorL2ProjectionCoeff g (J n) (hJ n) (hJi n) u)
      (vectorL2ProjectionCoeff g (J n) (hJ n) (hJi n) u)) atTop (𝓝 (‖u‖ ^ 2)) := by
  have he : (fun n => vectorGalerkinMass g (J n) (hJ n)
      (vectorL2ProjectionCoeff g (J n) (hJ n) (hJi n) u)
      (vectorL2ProjectionCoeff g (J n) (hJ n) (hJi n) u)) =
      fun n => ‖vectorL2Projection g (J n) (hJ n) u‖ ^ 2 := by
    funext n
    rw [← norm_sq_vectorCoreToL2, ← vectorL2Projection_eq_core g (J n) (hJ n) (hJi n)]
  rw [he]
  exact (vectorL2Projection_tendsto g J hJ hnest hdense u).norm.pow 2

end DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)]
  [∀ n, FiniteDimensional ℝ (V n)]

/-- Actual finite reversed evolutions have common completed-input bounds and their canonical
    initial reconstructed fields converge, assuming only increasing dense actual trial ranges. -/
theorem exists_reversed_vectorGalerkin_sequence [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    (J : ∀ n, V n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hnest : ∀ n, (vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range ≤
      (vectorCoreToL2 (S.family.metric c) (J (n + 1)) (hJ (n + 1))).range)
    (hdense : Dense (⋃ n, ((vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range :
      Set (TensorL2 1 0 (S.family.metric c)))))
    (u : TensorL2 1 0 (S.family.metric c)) :
    ∃ γ : ∀ n, ℝ → V n,
      (∀ n, γ n 0 = vectorL2ProjectionCoeff (S.family.metric c) (J n) (hJ n) (hJi n) u ∧
        ContinuousOn (γ n) (Icc (0 : ℝ) T) ∧
        (∀ t ∈ Ico (0 : ℝ) T, ∃ w : V n,
          HasDerivWithinAt (γ n) w (Ici (0 : ℝ)) t ∧
          ∀ v : V n, vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n) w v +
            vectorAdjointForm (S.family.metric (c - t)) (J n) (hJ n) (γ n t) v = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n) (γ n t) (γ n t) ≤
            ‖u‖ ^ 2 * Real.exp (B * t)) ∧
        IntervalIntegrable (fun t =>
          vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n) (γ n t) (γ n t)) volume 0 T ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          2 * (∫ s in (0 : ℝ)..t,
            vectorDirichletForm (S.family.metric (c - s)) (J n) (hJ n) (γ n s) (γ n s)) ≤
          ‖u‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t))) ∧
      Tendsto (fun n => vectorCoreToL2 (S.family.metric c) (J n) (hJ n) (γ n 0)) atTop (𝓝 u) := by
  choose γ hγ using fun n => exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS (J n) (hJ n) (hJi n) hT hreg hscalar u
  refine ⟨γ, hγ, ?_⟩
  have he : (fun n => vectorCoreToL2 (S.family.metric c) (J n) (hJ n) (γ n 0)) =
      fun n => vectorL2Projection (S.family.metric c) (J n) (hJ n) u := by
    funext n
    rw [(hγ n).1, ← vectorL2Projection_eq_core]
  rw [he]
  exact vectorL2Projection_tendsto (S.family.metric c) J hJ hnest hdense u

end DifferentialGeometry.PDE.RicciFlow
end
