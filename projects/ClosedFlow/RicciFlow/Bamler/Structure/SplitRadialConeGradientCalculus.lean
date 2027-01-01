/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitRadialConeStructureProof

/-! # Gradient calculus children of the split radial cone structure

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(lines 5838–5850). This file proves two of the three children of
`splitRadialConeStructure_of_children`:

* `gradientBracketVanishing : GradientBracketVanishingStatement`, from the torsion freeness of
  the Levi-Civita connection, `∇²u(v, w) = ⟨∇_v ∇u, w⟩` (`hessFun_eq_cov_local`) and the
  symmetry of the Hessian;
* `gradientPairingDeriv : GradientPairingDerivStatement`, from the metric compatibility of the
  Levi-Civita connection.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure.SplitRadialCone

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (𝔼 n) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N]

omit [T2Space N] in
/-- A tangent vector pairing to zero with every vector is zero. -/
theorem eq_zero_of_inner_eq_zero (g : SmoothRiemannianMetric (𝓡 n) N) {x : N}
    {u : TangentSpace (𝓡 n) x} (hu : ∀ w, g.inner x u w = 0) : u = 0 := by
  by_contra hne
  have hpos := g.pos x u hne
  rw [hu u] at hpos
  exact lt_irrefl _ hpos

/-- `∇²u(v, w) = ⟨∇_v ∇u, w⟩` for smooth `u`. -/
theorem hessTensorAt_eq_inner_cov (g : SmoothRiemannianMetric (𝓡 n) N) {u : N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (x : N) (v w : TangentSpace (𝓡 n) x) :
    hessTensorAt g u x (vec2 v w) =
      g.inner x ((LeviCivita g) (fun b => gradFun g u b) x v) w := by
  rw [hessTensorAt_apply]
  exact hessFun_eq_cov_local g isOpen_univ hu.contMDiffOn (mem_univ x) v w

omit [T2Space N] in
/-- The gradient of a smooth function is a differentiable section. -/
theorem mdifferentiableAt_gradFun (g : SmoothRiemannianMetric (𝓡 n) N) {u : N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (x : N) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, 𝔼 n))
      (fun b : N => TotalSpace.mk' (𝔼 n) b (gradFun g u b)) x :=
  (gradFun_contMDiff_total_section g hu x).mdifferentiableAt (by simp)

/-- **`GradientBracketVanishingStatement`.** -/
theorem gradientBracketVanishing : GradientBracketVanishingStatement.{u} := by
  intro n N _ _ _ _ _ g f h hf hh hH hfH x
  have hX := mdifferentiableAt_gradFun g hf x
  have hY := mdifferentiableAt_gradFun g hh x
  have htor := (LeviCivita g).torsion_apply hX hY
  rw [LeviCivita_torsion_eq_zero] at htor
  have h1 : (LeviCivita g) (fun b => gradFun g h b) x (gradFun g f x) = 0 := by
    refine eq_zero_of_inner_eq_zero g fun w => ?_
    rw [← hessTensorAt_eq_inner_cov g hh, hH x]
    rfl
  have h2 : (LeviCivita g) (fun b => gradFun g f b) x (gradFun g h x) = 0 := by
    refine eq_zero_of_inner_eq_zero g fun w => ?_
    rw [← hessTensorAt_eq_inner_cov g hf, hessTensorAt_apply,
      hessFun_symm_of_boundaryless g hf x, ← hessTensorAt_apply]
    exact hfH x w
  rw [h1, h2] at htor
  change (0 : TangentSpace (𝓡 n) x) = 0 - 0 -
    VectorField.mlieBracket (𝓡 n) (gradientFun g f) (gradientFun g h) x at htor
  simpa using htor.symm

/-- **`GradientPairingDerivStatement`.** -/
theorem gradientPairingDeriv : GradientPairingDerivStatement.{u} := by
  intro n N _ _ _ _ _ g f h hf hh x
  have hX := mdifferentiableAt_gradFun g hf x
  have hY := mdifferentiableAt_gradFun g hh x
  refine ⟨?_, fun v => ?_⟩
  · have happ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun m : N => (⟨m, g.inner m (gradFun g f m) (gradFun g h m)⟩ :
          TotalSpace ℝ (Bundle.Trivial N ℝ))) x :=
      ContMDiffAt.clm_bundle_apply₂ (F₁ := 𝔼 n) (F₂ := 𝔼 n) (F₃ := ℝ) (b := id)
        (g.contMDiff x) (gradFun_contMDiff_total_section g hf x)
        (gradFun_contMDiff_total_section g hh x)
    rw [Bundle.contMDiffAt_totalSpace] at happ
    exact happ.2.mdifferentiableAt (by simp)
  · have hmc := LeviCivita_isMetricCompatible g hX hY (mem_univ x) v
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z => g.inner z (gradFun g f z) (gradFun g h z)) x v = _
    rw [hmc, hessTensorAt_eq_inner_cov g hf, hessTensorAt_eq_inner_cov g hh]
    congr 1
    exact g.symm x _ _

end RicciFlow.Bamler.Structure.SplitRadialCone
