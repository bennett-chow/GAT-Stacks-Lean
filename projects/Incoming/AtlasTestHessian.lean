/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the initial current in the regular atlases.
-/
import RegularCurrent
import AtlasSegment

/-! # Pulling back the test forms for a potential current -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Matching degrees before or after pullback gives the same form. -/
theorem atlas_cast_form (b : V ≃ₘ⟮II, II⟯ U) {k l : ℕ} (h : k = l)
    (α : Form E U k) :
    castForm h (pullback b b.contMDiff α) = pullback b b.contMDiff (castForm h α) := by
  subst h
  rw [castForm_rfl, castForm_rfl]

/-- The complex structures agree in every argument of a pulled back form. -/
theorem atlas_j_form (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {k : ℕ} (α : Form E U k) :
    jPullback jPullbackSmooth (pullback b b.contMDiff α) =
      pullback b b.contMDiff (jPullback jPullbackSmooth α) := by
  apply ContMDiffSection.ext
  intro y
  ext v
  change α (b y) (fun i => mfderiv II II b y (canonicalRealTangentJ y (v i))) =
    α (b y) (fun i => canonicalRealTangentJ (b y) (mfderiv II II b y (v i)))
  exact congrArg (α (b y)) (funext fun i =>
    canonicalRealTangentJ_mfderiv (hb.mdifferentiable (by simp) y) (v i))

/-- The complex Hessian of a test form commutes with a holomorphic
change of presentation. This does not differentiate the potential. -/
theorem atlas_test_hessian (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {k : ℕ} (α : Form E U k) :
    formDdc jPullbackSmooth (pullback b b.contMDiff α) =
      pullback b b.contMDiff (formDdc jPullbackSmooth α) := by
  unfold formDdc formDc
  rw [atlas_j_form b hb, ← DifferentialForm.exteriorDerivative_pullback, atlas_j_form b hb,
    ← pullback_smul, ← DifferentialForm.exteriorDerivative_pullback]

/-- The inverse image of the compact set supporting a test remains compact. -/
theorem atlas_test_support (b : V ≃ₘ⟮II, II⟯ U) {k : ℕ} {α : Form E U k}
    (hα : IsTestForm α) : IsTestForm (pullback b b.contMDiff α) := by
  obtain ⟨K, hK, h⟩ := hα
  refine ⟨b.symm '' K, hK.image b.symm.continuous, ?_⟩
  intro y hy
  rw [pullback_apply, h (b y) (fun hx => hy ⟨b y, hx, b.symm_apply_apply y⟩)]
  ext v
  rfl

end MMPCheck
end
