/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DirichletSolution

/-! # Linearity of the weighted Sobolev graph -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint.MeasurableTangentFrame

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  (F : MeasurableTangentFrame g) (f : C^∞⟮I₄, M; ℝ⟯) (Ω : Set M)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted pair of a smooth test field and its covariant derivative. -/
def testGraphMap : dirichletTestFields Ω →ₗ[ℝ]
    (Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ) := by
  let v := fun W : dirichletTestFields Ω => F.valueL2 f W
  let d := fun W : dirichletTestFields Ω => F.derivL2 f W
  have hv (W : dirichletTestFields Ω) : ⇑(v W) =ᵐ[μ]
      fun x => Real.exp (f x / 2) • F.coords x (W.val x) :=
    (F.weightedCoords_memLp f W.val (dirichletTestFields_hasCompactSupport W)).coeFn_toLp
  refine { toFun := fun W => (v W, d W), map_add' := ?_, map_smul' := ?_ }
  · intro U W
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [hv (U+W), hv U, hv W, Lp.coeFn_add (v U) (v W)] with x h hU hW hsum
      change v (U+W) x = (v U + v W) x
      rw [h, hsum, Pi.add_apply, hU, hW, ← smul_add]
      congr 1
      ext i
      exact map_add _ _ _
    · change d (U+W) = d U + d W
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [d, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        F.inner_derivL2, map_add, LinearMap.add_apply]
      ring
  · intro a U
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [hv (a • U), hv U, Lp.coeFn_smul a (v U)] with x h hU hsmul
      change v (a • U) x = (a • v U) x
      rw [h, hsmul, Pi.smul_apply, hU, smul_comm]
      congr 1
      ext i
      exact (g.inner x (F.vec i x)).map_smul a (U.val x)
    · change d (a • U) = a • d U
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [d, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        F.inner_derivL2, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

@[simp] theorem testGraphMap_apply (U : dirichletTestFields Ω) :
    F.testGraphMap f Ω U = (F.valueL2 f U, F.derivL2 f U) := rfl

/-- The weighted zero-boundary Sobolev graph is a closed linear subspace. -/
def dirichletGraphSubmodule :
    Submodule ℝ (Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ) :=
  (LinearMap.range (F.testGraphMap f Ω)).topologicalClosure

@[simp] theorem mem_dirichletGraphSubmodule {Z} :
    Z ∈ F.dirichletGraphSubmodule f Ω ↔ Z ∈ F.dirichletGraph f Ω := Iff.rfl

end BryantBlueprint.MeasurableTangentFrame
