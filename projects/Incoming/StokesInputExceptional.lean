/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import StokesInputSmooth
import RicciFlow.Analysis.Elliptic.TestedStokes

/-! # Preventing loss of mixed mass on the deleted analytic set

The scalar cutoff is one along the deleted set and tends to zero off it.
The positive measures of the complementary factors control its Hessian.
All calculations take place on the compact resolution before restriction.
-/

open Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent
open scoped ContDiff Manifold Topology

namespace MMPCheck

section Compact

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]

attribute [local instance] ComplexManifold.realIsManifold

/-- If the differentiated cutoff is the difference of two positive
measures and one has mass at most ε, the error from changing one bounded
potential is at most twice its bound times ε. -/
theorem stokes_cutoff_error {n d : ℕ} (h : 2 + 2 * d = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (u ψ : C^∞⟮𝓘(ℝ, E), X; ℝ⟯) (T : Form E X (2 * d))
    (hT : exteriorDerivative T = 0) (hJ : jPullback jPullbackSmooth T = T)
    (l r : Measure X) [IsFiniteMeasure l] [IsFiniteMeasure r]
    (density : ∀ f : C^∞⟮𝓘(ℝ, E), X; ℝ⟯,
      topIntegral b (f • castForm h (wedge (manifoldDdc J ψ ψ.contMDiff) T)) =
        (∫ x, f x ∂l) - ∫ x, f x ∂r)
    {B ε : ℝ} (hB : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B) (hr : r.real univ ≤ ε) :
    |topIntegral b (ψ • castForm h (wedge (manifoldDdc J u u.contMDiff) T))| ≤
      2 * B * ε := by
  have hone (A : Form E X (n * 2)) : (1 : C^∞⟮𝓘(ℝ, E), X; ℝ⟯) • A = A := by
    ext x v
    exact one_mul (A x v)
  have hm := density 1
  rw [hone, mixed_stokes_total h b ψ T hT] at hm
  change (0 : ℝ) = (∫ _ : X, (1 : ℝ) ∂l) - ∫ _ : X, (1 : ℝ) ∂r at hm
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hm
  have hl := (sub_eq_zero.mp hm.symm).trans_le hr
  have bound (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ.real univ ≤ ε) :
      ‖∫ x, u x ∂μ‖ ≤ B * ε :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hu)).trans
      (mul_le_mul_of_nonneg_left hμ hB)
  rw [mixed_stokes_scalar h b u ψ (HasCompactSupport.of_compactSpace _) T hT hJ, density,
    ← Real.norm_eq_abs, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bound l hl) (bound r hr))

end Compact

/-- For each j, the row P j starts with the smooth background and ends
with the full mixed approximant. The cost of replacing one factor tends
to zero as the cutoff sharpens, uniformly in j. -/
theorem stokes_no_exceptional_mass {X : Type*} [MeasurableSpace X] {Z : Set X}
    (hz : MeasurableSet Z) {ψ : ℕ → X → ℝ} (ex : ExhaustsMass Z ψ)
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hn : ν Z = 0)
    (P : ℕ → ℕ → Measure X) (n : ℕ) {C : ℝ}
    (base : ∀ j k, (∫ x, ψ k x ∂P j 0) ≤ C * ∫ x, ψ k x ∂ν)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (step : ∀ j k i, i < n →
      (∫ x, ψ k x ∂P j (i + 1)) - (∫ x, ψ k x ∂P j i) ≤ a k)
    (weak : ∀ k, Tendsto (fun j => ∫ x, ψ k x ∂P j n) atTop (𝓝 (∫ x, ψ k x ∂μ))) :
    μ Z = 0 := by
  have est (k : ℕ) : (∫ x, ψ k x ∂μ) ≤ C * (∫ x, ψ k x ∂ν) + n * a k := by
    apply le_of_tendsto (weak k)
    filter_upwards with j
    have partialBound (i : ℕ) (hi : i ≤ n) :
        (∫ x, ψ k x ∂P j i) ≤ C * (∫ x, ψ k x ∂ν) + i * a k := by
      induction i with
      | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using base j k
      | succ i ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact (sub_le_iff_le_add'.mp (step j k i hi)).trans
          (add_le_add_left (ih (Nat.le_of_succ_le hi)) _)
    exact partialBound n le_rfl
  have hlim := ((ex.tendsto hz ν).const_mul C).add (ha.const_mul (n : ℝ))
  have he := le_of_tendsto_of_tendsto (ex.tendsto hz μ) hlim (Eventually.of_forall est)
  have hzero : μ.real Z ≤ 0 := by
    simpa only [measureReal_def, hn, ENNReal.toReal_zero, mul_zero, add_zero] using he
  exact (measureReal_eq_zero_iff (measure_ne_top μ Z)).mp
    (le_antisymm hzero measureReal_nonneg)

end MMPCheck
