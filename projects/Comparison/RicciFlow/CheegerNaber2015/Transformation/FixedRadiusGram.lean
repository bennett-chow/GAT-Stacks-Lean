/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.GradientGram

/-!
# Gram convergence of the reference-normalized prefix

Theorem 1.32, Section 3.2, Claim 2 of Cheeger--Naber requires the *same*
prefix coordinates to improve on every fixed ball. Here the original Gram
entries converge when splitting holds in radius-dependent coordinates on the
observation ball and in the original coordinates on a nested reference ball.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology Matrix

namespace DifferentialGeometry
open Geometry.Operator Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Improving splitting errors on two nested balls force each original prefix
Gram entry to converge to the identity on the larger ball. The sole volume
hypothesis is a uniform relative bound between those balls. The coordinate
matrices may vary arbitrarily with the index. -/
theorem tendsto_gradientGram_entry_of_reference_splittings
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (o : ∀ i, M i)
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) (C : ℕ → Matrix (Fin k) (Fin k) ℝ)
    {s r : ℝ} (hsr : s ≤ r) {δ ε : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (u i) (o i) r (ε i) ∧
      IsComponentSplittingOnBall (g i) (fun a y => ∑ b, C i a b * u i b y) (o i) s (δ i) ∧
      (riemannianVolumeMeasure I (M i) (g i)) (riemannianBallOf (g i) (o i) r) ≤
        ENNReal.ofReal D *
          (riemannianVolumeMeasure I (M i) (g i)) (riemannianBallOf (g i) (o i) s))
    (a b : Fin k) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let v := fun i a (y : M i) => ∑ j, C i a j * u i j y
    Tendsto (fun i => ∫⁻ x, ‖(gradientGram (g i) (v i) x - 1) a b‖ₑ
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) atTop (𝓝 0) := by
  dsimp only
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let K := (k : ℝ) ^ 2
  have hδ' : Tendsto (fun i => K * δ i) atTop (𝓝 0) := by simpa using hδ.const_mul K
  have hε' : Tendsto (fun i => K * ε i) atTop (𝓝 0) := by simpa using hε.const_mul K
  have hsmall : ∀ᶠ i in atTop, K * (D * (K * ε i)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun i => K * (D * (K * ε i))) atTop (𝓝 0) := by
      simpa using (hε'.const_mul D).const_mul K
    exact (hlim.eventually_lt_const (by norm_num)).mono fun _ ht => ht.le
  have hunit : ∀ᶠ i in atTop, K * δ i ≤ 1 :=
    (hδ'.eventually_lt_const zero_lt_one).mono fun _ ht => ht.le
  let L := (1 + ENNReal.ofReal D) * ENNReal.ofReal (4 * K)
  have hL : L ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top
  have hkε : Tendsto (fun i => ENNReal.ofReal (K * ε i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε'
  have hkδ : Tendsto (fun i => ENNReal.ofReal (K * δ i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hδ'
  have htotal : Tendsto (fun i => ENNReal.ofReal (K * δ i) + L * ENNReal.ofReal (K * ε i))
      atTop (𝓝 0) := by
    simpa using hkδ.add (ENNReal.Tendsto.const_mul hkε (Or.inr hL))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [h, hsmall, hunit] with i hi hsi hui
  apply (lintegral_gradientGram_entry_le_of_reference_splitting (g i) (u i) (C i)
    hsr hi.1 hi.2.1 hD hi.2.2 hsi a b).trans
  have hc : 2 * K * (1 + K * δ i) ≤ 4 * K := by
    nlinarith [mul_nonneg (show 0 ≤ K from sq_nonneg _) (sub_nonneg.mpr hui)]
  exact add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hc) _) _)

end DifferentialGeometry
