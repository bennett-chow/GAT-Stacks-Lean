/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateRegularity
import RicciFlow.CheegerJiangNaber.Transformation.NestedTransitions
import RicciFlow.CheegerJiangNaber.Splitting.Restriction

/-! Intrinsic splitting comparisons without an additional smoothness buffer. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive triangular splittings on contained balls compare in both
orders. The larger transformed splitting supplies the original regularity
and integrability; completeness and an external smoothness buffer are unnecessary. -/
theorem norm_transitions_of_contained_splittings
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {x y : M} {r R ε D : ℝ}
    (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g y R)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) x r ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) y R ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g y R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r)) :
    ‖A * B⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) ∧
      ‖B * A⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) := by
  have hBdet : B.det ≠ 0 := by
    have hp : 0 < B.det := by
      rw [Matrix.det_of_isLowerTriangular _ hBt]
      exact Finset.prod_pos (fun a _ => hBp a)
    exact hp.ne'
  have hU : IsOpen (riemannianBallOf g y R) :=
    isOpen_lt (continuous_riemannianEDist g y) continuous_const
  have hd : ∀ᵐ z ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g y R],
      ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) z :=
    ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet (fun z hz a =>
      ((hBu.original_smooth_of_invertible_transform hBdet a).contMDiffAt
        (hU.mem_nhds hz)).mdifferentiableAt (by simp))
  exact linfty_norm_gradient_transitions_sub_one_le_of_nested_errors g u hd hsub
    hAu.mass_ne_zero hAu.mass_ne_top hBu.mass_ne_top hAu.tolerance_pos.le hsmall hmass
    (hBu.original_integrable_gram_of_invertible_transform hBdet) hAt hBt hAp hBp
    (fun a b => (hAu.real_gram_bounds a b).2.le)
    (fun a b => (hBu.real_gram_bounds a b).2.le)

/-- A common positive finite subball compares two transformed splittings
without an external original-map domain or compact buffer. Both volume
ratios and the full restricted splitting tolerances remain explicit. -/
theorem norm_transitions_on_common_subball_of_mass
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p x y : M} {s R₁ R₂ ε D : ℝ} (hs : 0 < s) (hsR₁ : s ≤ R₁) (hsR₂ : s ≤ R₂)
    (hsub₁ : riemannianBallOf g p s ⊆ riemannianBallOf g x R₁)
    (hsub₂ : riemannianBallOf g p s ⊆ riemannianBallOf g y R₂)
    (hm0 : riemannianVolumeMeasure I M g (riemannianBallOf g p s) ≠ 0)
    (hmfin : riemannianVolumeMeasure I M g (riemannianBallOf g p s) ≠ ⊤)
    (hD : 0 ≤ D)
    (hmass₁ : riemannianVolumeMeasure I M g (riemannianBallOf g x R₁) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g p s))
    (hmass₂ : riemannianVolumeMeasure I M g (riemannianBallOf g y R₂) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g p s))
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) x R₁ ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) y R₂ ε)
    (hsmall : (k : ℝ) * (2 * (D + 1) * ε) ≤ 1 / 2) :
    ‖A * B⁻¹ - 1‖ ≤ gramTransitionConstant k * (2 * (D + 1) * ε) ∧
      ‖B * A⁻¹ - 1‖ ≤ gramTransitionConstant k * (2 * (D + 1) * ε) := by
  have hε := hAu.tolerance_pos
  let η := 2 * (D + 1) * ε
  have hη : 0 < η := by dsimp [η]; positivity
  have hDε : 0 ≤ D * ε := mul_nonneg hD hε.le
  have hεη : ε ≤ η := by dsimp [η]; nlinarith
  have hDεη : D * ε < η := by dsimp [η]; nlinarith
  have hA := hAu.of_subset_of_mass_le hs hsR₁ hη hεη hD hDεη hsub₁ hm0 hmfin hmass₁
  have hB := hBu.of_subset_of_mass_le hs hsR₂ hη hεη hD hDεη hsub₂ hm0 hmfin hmass₂
  have hh := norm_transitions_of_contained_splittings (Subset.refl _)
    hAt hBt hAp hBp hA hB (D := 1) (by simpa only [one_mul] using hsmall) (by simp)
  simpa only [one_mul, η] using hh

end CheegerJiangNaber
