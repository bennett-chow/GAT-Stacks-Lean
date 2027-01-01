/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The block differential of an actual product transition

The input is equality of the actual transition germ after forgetting only
the open-time subtype. Its block differential is proved by the chain rule.
-/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]

set_option backward.isDefEq.respectTransparency false in
/-- A literal time-preserving spatial transition germ has the corresponding
block differential. No derivative formula for that transition is assumed. -/
theorem mfderiv_time_product_of_coordinate_germ
    (T S : TopologicalSpace.Opens ℝ) (Γ : T × M → S × N) (χ : M → N)
    (p : T × M)
    (differentiable : MDifferentiableAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) Γ p)
    (spatial : MDifferentiableAt I J χ p.2)
    (germ : (fun w : T × M => (((Γ w).1 : ℝ), (Γ w).2)) =ᶠ[𝓝 p]
      (fun w => ((w.1 : ℝ), χ w.2)))
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) Γ p v =
      (v.1, mfderiv I J χ p.2 v.2) := by
  let forget : S × N → ℝ × N := fun w => ((w.1 : ℝ), w.2)
  have subtype (R : TopologicalSpace.Opens ℝ) (t : R) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : R → ℝ) t :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := R) (n := ∞)).mdifferentiableAt (by simp)
  have df : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) forget (Γ p) :=
    (subtype S (Γ p).1).prodMap mdifferentiableAt_id
  have forgetDerivative (z : S × N) (w : TangentSpace (𝓘(ℝ).prod J) z) :
      mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) forget z w = (w.1, w.2) := by
    rw [show forget = Prod.map (Subtype.val : S → ℝ) (id : N → N) from rfl,
      mfderiv_prodMap (subtype S z.1) mdifferentiableAt_id,
      mfderiv_subtype_val, mfderiv_id]
    rfl
  have equal := congrArg (fun A => A v)
    (germ.mfderiv_eq (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ).prod J))
  change mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (forget ∘ Γ) p v =
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J)
      (Prod.map (Subtype.val : T → ℝ) χ) p v at equal
  rw [mfderiv_comp p df differentiable] at equal
  change mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) forget (Γ p)
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) Γ p v) =
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J)
      (Prod.map (Subtype.val : T → ℝ) χ) p v at equal
  rw [forgetDerivative, mfderiv_prodMap (subtype T p.1) spatial, mfderiv_subtype_val] at equal
  exact equal

end RicciFlow.VolumeDichotomy
