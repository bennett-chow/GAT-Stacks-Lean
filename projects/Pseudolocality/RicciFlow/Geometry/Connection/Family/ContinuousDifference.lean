/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceContinuity

/-! # Continuity of actual connection differences up to time endpoints -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Connection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual difference of connections satisfies the three-connection identity. -/
theorem connection_difference_sub_reference
    (cov₀ cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) :
    CovariantDerivative.difference cov₁ cov₂ x v w =
      CovariantDerivative.difference cov₁ cov₀ x v w -
        CovariantDerivative.difference cov₂ cov₀ x v w := by
  obtain ⟨σ, hσ⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  rw [← hσ]
  change (cov₁.isCovariantDerivativeOnUniv.difference cov₂.isCovariantDerivativeOnUniv x (σ x)) w =
    (cov₁.isCovariantDerivativeOnUniv.difference cov₀.isCovariantDerivativeOnUniv x (σ x)) w -
      (cov₂.isCovariantDerivativeOnUniv.difference cov₀.isCovariantDerivativeOnUniv x (σ x)) w
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) σ.mdifferentiableAt,
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) σ.mdifferentiableAt,
    IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) σ.mdifferentiableAt]
  simp only [sub_apply]
  abel

variable [I.Boundaryless]
/-- Continuous chart Christoffel coefficients imply continuity of the actual
connection difference from one fixed reference, including closed-set endpoints. -/
theorem continuousOn_connection_difference_of_chartChristoffel
    {T : Type*} [TopologicalSpace T] (g : T → SmoothRiemannianMetric I M)
    (g₀ : SmoothRiemannianMetric I M) {J : Set T} (x : M)
    (hconn : ∀ i j k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t => chartChristoffel (g t) x i j k (extChartAt I x x)) J)
    (u w : TangentSpace I x) :
    ContinuousOn (fun t => CovariantDerivative.difference
      (LeviCivita (g t)) (LeviCivita g₀) x u w) J := by
  intro s hs
  have ht := tendsto_leviCivita_difference_zero_of_chartChristoffel g (g s) x
    (fun i j k => hconn i j k s hs) u w
  have hh := ht.add (tendsto_const_nhds (x := CovariantDerivative.difference
    (LeviCivita (g s)) (LeviCivita g₀) x u w))
  simp only [zero_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [connection_difference_sub_reference (LeviCivita g₀)
    (LeviCivita (g t)) (LeviCivita (g s))]
  abel

end RicciFlow.Geometry.Connection
