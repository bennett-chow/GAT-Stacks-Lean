/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Annular
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.ExteriorBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.ShellIntegrability

/-! # The integrability step in Law's Lemma 3.7

After multiplying the squared tensor norm by a polynomial weight on the end,
Lemma 3.6 gives exponential decay of the product. Cancelling the exponential
before summing the shells gives integrability in the soliton measure.
-/

noncomputable section
open Filter Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exterior drift-subharmonicity and vanishing of the polynomially weighted
tensor norm squared give integrability against the increasing soliton weight. -/
theorem NormalizedSmoothSoliton.integrable_exp_mul_of_weighted_subharmonic
    (h : NormalizedSmoothSoliton g f) (q : C^∞⟮I₄, M; ℝ⟯) (hq : ∀ x, 0 ≤ q x)
    {D N : ℕ} (hN : D + 2 ≤ N) {K S : ℝ} (hK : 0 ≤ K)
    (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ D)
    (hsub : ∀ x, S < f x → 0 ≤ weightedLaplacian g (-f) (f ^ N * q) x)
    (hlim : Tendsto (fun x => f x ^ N * q x) (comap (f : M → ℝ) atTop) (𝓝 0)) :
    Integrable (fun x => Real.exp (f x) * q x) (riemannianVolumeMeasure I₄ M g) := by
  let μ := riemannianVolumeMeasure I₄ M g
  let _ : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I₄) (M := M) g
  obtain ⟨C, hC, hb⟩ := h.toChart.le_exp_neg_of_drift_subharmonic (f ^ N * q) S
    h.compact_sublevels hsub hlim
  exact integrable_exp_mul_of_polynomial_exp_bound μ f.contMDiff.continuous q.contMDiff.continuous
    h.toChart.potential_nonneg hq h.compact_sublevels hN hK hC.le hvol hb

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

/-- Law, Lemma 3.7 on the smooth normalized four-dimensional soliton. The
hypothesis about all polynomial weights applies to the very same stable
tensor which occurs in the weighted integral. -/
theorem NormalizedSmoothSoliton.integrable_tensorSquare_of_rapid_decay
    (hs : NormalizedSmoothSoliton g f)
    (h : Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) (n := ∞) 2)
    (hh : SteadyStabilityEquation g (-f) h)
    {K S V : ℝ} {D : ℕ} (hV : 0 ≤ V)
    (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ n + 1} ≤ V * (n + 1 : ℝ) ^ D)
    (hcurv : ∀ x, S ≤ f x → f x * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ K)
    (hrapid : ∀ N : ℕ, Tendsto (fun x => f x ^ N * normSq0S g x 2 (h x))
      (comap (f : M → ℝ) atTop) (𝓝 0)) :
    Integrable (fun x => Real.exp (f x) * normSq0S g x 2 (h x))
      (riemannianVolumeMeasure I₄ M g) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1024 * K)
  let n := max D m
  have hc : 1024 * K + 1 ≤ (n : ℝ) + 2 := by
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast le_max_right D m
    linarith
  let T := max S (2 * ((n : ℝ) + 2) ^ 2)
  apply hs.integrable_exp_mul_of_weighted_subharmonic (tensorSquare g h)
    (fun x => normSq0S_nonneg g x 2 (h x)) (Nat.add_le_add_right (le_max_left D m) 2)
    hV hvol (S := T) _ (hrapid (n + 2))
  intro x hx
  apply hs.toChart.weighted_tensorSquare_subharmonic hh n x
    (hcurv x ((le_max_left ..).trans hx.le)) hc ((le_max_right ..).trans hx.le)

/-- The smooth form of Law's Lemma 3.7 with decay measured in the
named normal chart and the geometric inputs supplied by the cylindrical end. -/
theorem NormalEndChart.integrable_stable_tensor_of_rapid_decay (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (hcurv : C.ScaledCurvatureEstimates)
    (h : Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) (n := ∞) 2)
    (hh : SteadyStabilityEquation g (-f) h) {D : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ n + 1} ≤ V * (n + 1 : ℝ) ^ D)
    (hrapid : ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k * normSq0S g (C.chart x) 2 (h (C.chart x)))
      (comap (norm : Euc 4 → ℝ) atTop) (𝓝 0)) :
    Integrable (fun x => Real.exp (f x) * normSq0S g x 2 (h x))
      (riemannianVolumeMeasure I₄ M g) := by
  obtain ⟨K, S, hR⟩ := hcurv.potential_curvature_bound
  apply hs.integrable_tensorSquare_of_rapid_decay h hh hV hvol hR
  intro k
  apply C.tendsto_of_chart
  apply (hrapid k).congr'
  filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
  rw [C.potential_eq x ((C.source_iff x).mpr hx)]

end BryantBlueprint
