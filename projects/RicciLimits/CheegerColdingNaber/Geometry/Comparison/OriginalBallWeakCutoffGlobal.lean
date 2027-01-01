/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.OriginalBallWeakCutoff

/-! Complete one-sided cutoff data on the original B2/B(3/2) geometry. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The fixed original-ball cutoff has a smooth lower support with the
uniform Laplacian bound at every point, including outside its support. -/
theorem exists_lower_original_ball_cutoff_support
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (x : M) :
    let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧
      -(4 * CutoffProfile.derivBound *
          (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
        16 * CutoffProfile.derivBound) ≤ laplacian (LeviCivita g) g ψ x := by
  let χ := fun y => CutoffProfile.value (4 * (riemannianEDistOf g o y).toReal - 5)
  let D := 4 * CutoffProfile.derivBound *
      (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 3 +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + 16 * CutoffProfile.derivBound
  have hD : 0 ≤ D := by
    have := CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  have hsupp : ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x := by
    by_cases hx : x ∈ riemannianClosedBallOf g o (7 / 4)
    · exact exists_lower_original_ball_cutoff_support_of_local_ricci g hg o hq hRic hx
    · have hd : 7 / 4 < (riemannianEDistOf g o x).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num)
          (riemannianEDistOf_ne_top g o x)).mp (lt_of_not_ge hx)
      have hx0 : χ x = 0 := CutoffProfile.zero_of_two_le (by linarith)
      refine ⟨fun _ => 0, contMDiffAt_const, hx0.symm, ?_, ?_⟩
      · exact Eventually.of_forall fun y => (CutoffProfile.mem_Icc _).1
      · rw [laplacian_const]
        linarith
  exact hsupp
end DifferentialGeometry
