/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import LabelUpperInputs

/-! # The incoming distance on the supplied common open -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {N O : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [TopologicalSpace O] [ChartedSpace E O] [IsManifold 𝓘(ℂ, E) ∞ O]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Only the restriction to D is used. There is no comparison of
intrinsic distances on the larger open submanifolds. -/
theorem label_distance [T2Space N] [T2Space O]
    (kT : SmoothRiemannianMetric II N) (g₀ : SmoothRiemannianMetric II O)
    (j : N → O) (hj : ContMDiff II II ∞ j) (iso : nativeDiscPointIsometry kT g₀ j)
    (D : TopologicalSpace.Opens N) (D₁ : TopologicalSpace.Opens O) (f : D ≃ₘ⟮II, II⟯ D₁)
    (agree : ∀ x : D, j x.val = (f x).val) (x y : D) :
    riemannianEDistOf (kT.restrictOpen D) x y =
      riemannianEDistOf (g₀.restrictOpen D₁) (f x) (f y) := by
  have lift : nativeDiscPointIsometry (kT.restrictOpen D) g₀
      ((Subtype.val : D₁ → O) ∘ f) := by
    rw [show (Subtype.val : D₁ → O) ∘ f = j ∘ (Subtype.val : D → N)
      from (funext agree).symm]
    intro p u v
    rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_comp p
      (hj.mdifferentiableAt (by decide)) (contMDiff_subtype_val.mdifferentiableAt
        (by decide : (∞ : ℕ∞ω) ≠ 0)), mfderiv_subtype_val]
    exact iso p.val u v
  have eq : kT.restrictOpen D = Diffeomorph.pullbackMetricCross (g₀.restrictOpen D₁) f := by
    apply SmoothRiemannianMetric.ext_inner
    intro p u v
    rw [lift, Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (f.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val]
    rfl
  rw [eq, riemannianEDistOf_pullbackMetricCross]

end MMPCheck.Projective
end
