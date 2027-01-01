/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ProperSmoothCutoffFamily
import RicciFlow.Analysis.Calculus.CutoffProfileBounds
import RicciFlow.Geometry.Operator.SmoothCutoffBounds

/-! # Uniform actual derivative bounds for a common proper cutoff family -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Manifold RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every fixed smooth cutoff profile produces one common real-radius family
with inverse-radius actual gradient plus absolute Laplacian bounds on every slice.
The profile need not have bounded derivatives on the negative half-line. -/
theorem uniform_proper_smooth_cutoff_family
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hproper : IsProperMap ρ)
    (hρ₁ : ∀ x, 1 ≤ ρ x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ J, ∀ x : M,
      Real.sqrt ((g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x)) ≤ C ∧
      |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ C)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη₀₁ : ∀ s, 0 ≤ s → η s ∈ Icc (0 : ℝ) 1)
    (hη₁ : ∀ s ∈ Icc (0 : ℝ) 1, η s = 1) (hη₀ : ∀ s, 2 ≤ s → η s = 0) :
    ∃ D : ℝ, 0 ≤ D ∧
      let χ := fun A : ℝ => fun x : M => η (ρ x / A)
      (∀ A, 1 ≤ A → ContMDiff I 𝓘(ℝ) ∞ (χ A) ∧ HasCompactSupport (χ A) ∧
        (∀ x, χ A x ∈ Icc (0 : ℝ) 1) ∧
        tsupport (χ A) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * A) ∧
        ∀ t ∈ J, ∀ x : M,
          Real.sqrt ((g t).inner x (gradientFun (g t) (χ A) x)
            (gradientFun (g t) (χ A) x)) +
          |laplacian (LeviCivita (g t)) (g t) (χ A) x| ≤ D / A) ∧
      (∀ K : Set M, IsCompact K → ∀ᶠ A in atTop, EqOn (χ A) (fun _ => 1) K) ∧
      (∀ x, Tendsto (fun A => χ A x) atTop (𝓝 1)) := by
  obtain ⟨D₀, hD₀, hderiv⟩ := exists_cutoff_profile_derivative_bounds hη hη₀
  obtain ⟨hfam, hevent, hlim⟩ := proper_smooth_cutoff_family hρ hproper hρ₁ hη hη₀₁ hη₁ hη₀
  refine ⟨D₀ * (2 * C + C ^ 2), by positivity, ?_, hevent, hlim⟩
  intro A hA
  obtain ⟨hsmooth, hcompact, h01, hsupp⟩ := hfam A hA
  refine ⟨hsmooth, hcompact, h01, hsupp, ?_⟩
  intro t ht x
  have hx : 0 ≤ ρ x / A := div_nonneg (zero_le_one.trans (hρ₁ x)) (zero_le_one.trans hA)
  have hh := smooth_cutoff_gradient_laplacian_bounds_at (g t) hρ hη hD₀ hC hA x
    (hderiv _ hx).1 (hderiv _ hx).2
    (fun y => ((Real.sqrt_le_iff).mp (hb t ht y).1).2) (fun y => (hb t ht y).2)
  exact (add_le_add hh.1 hh.2).trans_eq (by ring)

end RicciFlow.Geometry.Operator
