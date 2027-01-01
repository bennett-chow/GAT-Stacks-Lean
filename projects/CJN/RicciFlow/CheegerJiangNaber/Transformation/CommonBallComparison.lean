/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.NestedTransitions
import RicciFlow.CheegerJiangNaber.Splitting.Restriction

/-! Compare positive triangular splitting transformations through an actual common subball. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ProbabilityTheory ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compare positive triangular transformations on different balls through
one common subball. Its volume ratios, compact smooth buffer and smallness
budget are explicit; no same-center comparison is silently reused. -/
theorem norm_transitions_on_common_subball
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u a) U)
    {p x y : M} {s R₁ R₂ ε D : ℝ} (hs : 0 < s)
    (hLK : riemannianBallOf g p s ⊆ K) (hsR₁ : s ≤ R₁) (hsR₂ : s ≤ R₂)
    (hsub₁ : riemannianBallOf g p s ⊆ riemannianBallOf g x R₁)
    (hsub₂ : riemannianBallOf g p s ⊆ riemannianBallOf g y R₂)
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
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hε := hAu.tolerance_pos
  let η := 2 * (D + 1) * ε
  have hη : 0 < η := by dsimp [η]; positivity
  have hDε : 0 ≤ D * ε := mul_nonneg hD hε.le
  have hεη : ε ≤ η := by dsimp [η]; nlinarith
  have hDεη : D * ε < η := by dsimp [η]; nlinarith
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hs
  have hA := hAu.of_subset_of_mass_le hs hsR₁ hη hεη hD hDεη hsub₁ hm0 hmfin hmass₁
  have hB := hBu.of_subset_of_mass_le hs hsR₂ hη hεη hD hDεη hsub₂ hm0 hmfin hmass₂
  have hSm : MeasurableSet (riemannianBallOf g p s) :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have hh := linfty_norm_gradient_transitions_sub_one_le_of_contMDiffOn
    g u hU hK hKU hLK (Subset.refl _) hSm hu hm0 hη.le
    (D := 1) (by simpa only [one_mul] using hsmall) (by simp)
    hAt hBt hAp hBp (fun a b => (hA.real_gram_bounds a b).2.le)
    (fun a b => (hB.real_gram_bounds a b).2.le)
  simpa only [one_mul, η, gramTransitionConstant] using hh

end CheegerJiangNaber
