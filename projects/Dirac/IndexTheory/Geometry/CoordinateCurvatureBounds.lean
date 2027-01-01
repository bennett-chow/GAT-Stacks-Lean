import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelBounds
import DifferentialGeometry.Geometry.Curvature.Riemann.Defs
import Mathlib.Tactic

/-! # Curvature from the actual first two metric coefficient derivatives -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/- The following finite-sum estimate is reused verbatim from the pinned
DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RiemannTensor
private lemma, keeping the original proof while avoiding unrelated convergence
and elliptic imports. -/
private theorem chartRiemannTensor_abs_le
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank Real E)) {z : E}
    {Mg Md : Real} (hMg0 : 0 ≤ Mg)
    (hMg : ∀ a b c : Fin (Module.finrank Real E),
      |chartChristoffel (I := I) g α a b c z| ≤ Mg)
    (hMd : ∀ d a b c : Fin (Module.finrank Real E),
      |partialDeriv (E := E) d (chartChristoffel (I := I) g α a b c) z| ≤ Md) :
    |chartRiemannTensor (I := I) g α i j k l z| ≤
      2 * Md + 2 * (Module.finrank Real E : Real) * Mg ^ 2 := by
  classical
  rw [chartRiemannTensor_def]
  have h1 : |partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) z -
      partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) z| ≤ Md + Md := by
    have hneg : partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) z -
        partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) z =
        partialDeriv (E := E) j (chartChristoffel (I := I) g α i k l) z +
          -(partialDeriv (E := E) k (chartChristoffel (I := I) g α i j l) z) := by ring
    rw [hneg]
    exact (abs_add_le _ _).trans (add_le_add (hMd j i k l) (by rw [abs_neg]; exact hMd k i j l))
  have h2 : |∑ m : Fin (Module.finrank Real E),
      (chartChristoffel (I := I) g α j m l z * chartChristoffel (I := I) g α i k m z -
        chartChristoffel (I := I) g α k m l z * chartChristoffel (I := I) g α i j m z)| ≤
      (Module.finrank Real E : Real) * (2 * Mg * Mg) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin (Module.finrank Real E))),
        |chartChristoffel (I := I) g α j m l z * chartChristoffel (I := I) g α i k m z -
          chartChristoffel (I := I) g α k m l z * chartChristoffel (I := I) g α i j m z| ≤
          2 * Mg * Mg := by
      intro m _
      have hneg : chartChristoffel (I := I) g α j m l z * chartChristoffel (I := I) g α i k m z -
          chartChristoffel (I := I) g α k m l z * chartChristoffel (I := I) g α i j m z =
          chartChristoffel (I := I) g α j m l z * chartChristoffel (I := I) g α i k m z +
            -(chartChristoffel (I := I) g α k m l z *
              chartChristoffel (I := I) g α i j m z) := by
        ring
      rw [hneg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul]
      exact (add_le_add
        (mul_le_mul (hMg j m l) (hMg i k m) (abs_nonneg _) hMg0)
        (mul_le_mul (hMg k m l) (hMg i j m) (abs_nonneg _) hMg0)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmain := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hb : Md + Md ≤ 2 * Md := by linarith
  have hc : (Module.finrank Real E : Real) * (2 * Mg * Mg) =
      2 * (Module.finrank Real E : Real) * Mg ^ 2 := by
    ring
  linarith [hmain, hb, hc.le, hc.ge]

/-- Full coordinate Riemann curvature is controlled by the actual inverse
metric and first two metric derivatives. The second derivative enters linearly;
the first derivative enters quadratically. No curvature bound is an input. -/
theorem chartRiemannTensor_abs_le_of_metric_jet_bounds
    (g : SmoothRiemannianMetric I M) (α : M) {z : E}
    (hz : z ∈ interior (extChartAt I α).target)
    {A Q S : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hinv : ∀ i j, |chartInvGramOnE (I := I) g α i j z| ≤ A)
    (hfirst : ∀ d i j,
      |partialDeriv (E := E) d (chartGramOnE (I := I) g α i j) z| ≤ Q)
    (hsecond : ∀ d e i j,
      |partialDeriv (E := E) d
        (partialDeriv (E := E) e (chartGramOnE (I := I) g α i j)) z| ≤ S)
    (i j k l : Fin (Module.finrank ℝ E)) :
    |chartRiemannTensor (I := I) g α i j k l z| ≤
      3 * (Module.finrank ℝ E : ℝ) * A * S +
        (15 / 2) * (Module.finrank ℝ E : ℝ) ^ 3 * A ^ 2 * Q ^ 2 := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hbracket := chartChristoffelBracket_abs_le g α z hfirst
  have hdbracket := chartChristoffelBracketDeriv_abs_le g α z hsecond
  have hdinv := invGramD_abs_le g α hz hA hinv hfirst
  have hchr (a b c) : |chartChristoffel (I := I) g α a b c z| ≤
      (1 / 2) * n * A * (3 * Q) :=
    christoffel_abs_le g α z a b c hA (hinv c) (hbracket a b)
  have hdchr (d a b c) :
      |partialDeriv (E := E) d (chartChristoffel (I := I) g α a b c) z| ≤
        (1 / 2) * n * (n ^ 2 * A ^ 2 * Q * (3 * Q) + A * (3 * S)) :=
    christoffelD_abs_le g α hz d a b c hA (by positivity)
      (hinv c) (hdinv d c) (hbracket a b) (hdbracket d a b)
  have hb := chartRiemannTensor_abs_le g α i j k l
    (by positivity : 0 ≤ (1 / 2 : ℝ) * n * A * (3 * Q)) hchr hdchr
  refine hb.trans_eq ?_
  dsimp only [n]
  ring

end IndexTheory
