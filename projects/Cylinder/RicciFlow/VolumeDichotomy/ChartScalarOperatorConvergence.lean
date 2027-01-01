/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ChartScalarOperatorError
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformJets
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators

/-! # Actual scalar operator convergence from covariant metric convergence

Native metric-jet comparison supplies inverse-Gram and Christoffel convergence.
The finite operator estimate then proves compact uniform scalar Laplacian and
gradient-square convergence; neither operator convergence is assumed.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Uniform operator convergence on a compact coordinate cylinder, derived
from the actual all-order covariant metric convergence. The coefficient and
scalar derivative bounds concern only the smooth model on this fixed compact. -/
theorem eventually_chart_scalar_operator_error_le
    (R : SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : IsSeqCompact S)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, metricDerivNormSupOn K r (G n t) (g t) R < ε)
    (p : M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hcont : ∀ i j : Fin (Module.finrank ℝ E), ∀ r : ℕ, ContinuousOn
      (fun z : ℝ × E => iteratedFDeriv ℝ r (chartGramOnE (I := I) (g z.1) p i j) z.2)
      (S ×ˢ W))
    {Q : Set E} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (f : ℝ → E → ℝ) (hf : ∀ t ∈ S, ∀ z ∈ Q, ContDiffAt ℝ 2 (f t) z)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hInv : ∀ t ∈ S, ∀ z ∈ Q, ∀ i j, |chartInvGramOnE (I := I) (g t) p i j z| ≤ A)
    (hChr : ∀ t ∈ S, ∀ z ∈ Q, ∀ i j k, |chartChristoffel (I := I) (g t) p i j k z| ≤ A)
    (hd : ∀ t ∈ S, ∀ z ∈ Q, ∀ i, |fderiv ℝ (f t) z (chartModelBasis E i)| ≤ D)
    (he : ∀ t ∈ S, ∀ z ∈ Q, ∀ i j,
      |fderiv ℝ (fderiv ℝ (f t)) z (chartModelBasis E i) (chartModelBasis E j)| ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ S, ∀ x ∈ (chartAt H p).source, extChartAt I p x ∈ Q →
      |laplacian (LeviCivita (G n t)) (G n t) (f t ∘ extChartAt I p) x -
        laplacian (LeviCivita (g t)) (g t) (f t ∘ extChartAt I p) x| ≤ ε ∧
      |normGradSqFun (G n t) (f t ∘ extChartAt I p) x -
        normGradSqFun (g t) (f t ∘ extChartAt I p) x| ≤ ε := by
  let d : ℝ := Module.finrank ℝ E
  let B : ℝ := d ^ 2 * (D + 2 * d * ((A + 1) * D)) + d ^ 2 * D ^ 2
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let δ := min 1 (ε / (B + 1))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδε : B * δ ≤ ε := calc
    _ ≤ (B + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ ≤ (B + 1) * (ε / (B + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
  have hgram := fun (i j : Fin (Module.finrank ℝ E)) (K : Set E)
      (hK : IsCompact K) (hKW : K ⊆ W) (r : ℕ) =>
    uniform_chartGram_jets_of_metricDerivNormSupOn R G g S hconv p hK
      (Subset.trans hKW hWt) r i j
  have hI : ∀ᶠ n in atTop, ∀ i j : Fin (Module.finrank ℝ E), ∀ t ∈ S, ∀ z ∈ Q,
      |chartInvGramOnE (I := I) (G n t) p i j z - chartInvGramOnE (I := I) (g t) p i j z| ≤ δ := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    obtain ⟨N, hN⟩ := uniform_spatial_jets_chartInvGram_of_gram hS G g p hW hWt
      hgram hcont i j hQ hQW 0 δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht z hz
    simpa only [iteratedFDeriv_zero_eq_comp, comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using hN n hn t ht z hz
  have hC : ∀ᶠ n in atTop, ∀ i j k : Fin (Module.finrank ℝ E), ∀ t ∈ S, ∀ z ∈ Q,
      |chartChristoffel (I := I) (G n t) p i j k z -
        chartChristoffel (I := I) (g t) p i j k z| ≤ δ := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro k
    obtain ⟨N, hN⟩ := uniform_spatial_jets_chartChristoffel_of_gram hS G g p hW hWt
      hgram hcont i j k hQ hQW 0 δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    intro t ht z hz
    simpa only [iteratedFDeriv_zero_eq_comp, comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using hN n hn t ht z hz
  filter_upwards [hI, hC] with n hnI hnC
  intro t ht x hx hz
  have hInvG (i j) : |chartInvGramOnE (I := I) (G n t) p i j (extChartAt I p x)| ≤ A + 1 := by
    have hp := abs_add_le
      (chartInvGramOnE (I := I) (G n t) p i j (extChartAt I p x) -
        chartInvGramOnE (I := I) (g t) p i j (extChartAt I p x))
      (chartInvGramOnE (I := I) (g t) p i j (extChartAt I p x))
    rw [sub_add_cancel] at hp
    exact hp.trans ((add_le_add (hnI i j t ht _ hz) (hInv t ht _ hz i j)).trans (by linarith))
  have hl := laplacian_difference_le_chart_bounds (g t) (G n t) p (f t) hx (hf t ht _ hz)
    (by linarith : 0 ≤ A + 1) hδ.le hInvG (fun i j k => (hChr t ht _ hz i j k).trans (by linarith))
    (fun i j => hnI i j t ht _ hz) (fun i j k => hnC i j k t ht _ hz)
    (hd t ht _ hz) (he t ht _ hz)
  have hg := normGradSq_difference_le_chart_bounds (g t) (G n t) p (f t) hx hD hδ.le
    (fun i j => hnI i j t ht _ hz) (hd t ht _ hz)
  constructor
  · apply hl.trans
    calc
      _ = (d ^ 2 * (D + 2 * d * ((A + 1) * D))) * δ := by dsimp [d]; ring
      _ ≤ B * δ := mul_le_mul_of_nonneg_right
        (by dsimp [B]; exact le_add_of_nonneg_right (by positivity)) hδ.le
      _ ≤ ε := hδε
  · apply hg.trans
    calc
      _ = (d ^ 2 * D ^ 2) * δ := by dsimp [d]; ring
      _ ≤ B * δ := mul_le_mul_of_nonneg_right
        (by dsimp [B]; exact le_add_of_nonneg_left (by positivity)) hδ.le
      _ ≤ ε := hδε

end RicciFlow.VolumeDichotomy
