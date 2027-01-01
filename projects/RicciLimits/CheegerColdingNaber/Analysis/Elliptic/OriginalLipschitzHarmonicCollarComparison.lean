/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LipschitzHarmonicCollarComparisonLimit
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientLimit

/-! Boundary energy comparison from the original CN harmonic error inputs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B2 Ricci and squared gradient errors tending to zero suffice for
the boundary comparison on the full original B1. No harmonic gradient bound is
an input. The actual intrinsic Lipschitz competitors require uniform closeness
only on a fixed outer collar, and
bounded normalized energy; constructing them from limit-space data is separate. -/
theorem tendsto_original_lipschitz_harmonic_collar_energy_positive_difference
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 < a)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (f h : ∀ i, M i → ℝ)
    (Kf : ℕ → ℝ≥0)
    (hf : ∀ i x y, edist (f i x) (f i y) ≤ (Kf i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (h i) x = 0)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 1 \
      riemannianBallOf (g i) (o i) (1 - a) → |f i x - h i x| ≤ δ i)
    {B : ℝ} (hB : 0 ≤ B) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (h i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (h i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    let energy (u : ∀ i, M i → ℝ) (i : ℕ) :=
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
    (∀ᶠ i in atTop, energy f i ≤ B) →
    Tendsto (fun i => max 0 (energy h i - energy f i)) atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG energy hEB
  have hgradient := eventually_original_radius_gradient_le_one_add
    M g hg o hn (fun _ => 1) (fun _ => by norm_num) κ hκ hκzero
    (by simpa only [mul_one, one_pow, div_one] using hRic) h
    (by simpa only [mul_one] using hh) (by simpa only [mul_one] using hharm)
    (by simpa only [mul_one] using hGi) (by simpa only [mul_one] using hG)
    1 (by norm_num)
  have hRic1 : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
        (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    filter_upwards [hκzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    intro x hx v
    have hc : -((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) := by
      have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg (g i) x v)).trans
      (hRic i x hx v)
  exact tendsto_lipschitz_harmonic_collar_energy_positive_difference
    M g hg o hn ha hRic1 f h Kf hf
    (fun i => (hh i).mono (riemannianBallOf_mono (g i) (o i) (by norm_num : (1 : ℝ) ≤ 2)))
    (fun i x hx => hharm i x ((riemannianBallOf_mono (g i) (o i)
      (by norm_num : (1 : ℝ) ≤ 2)) hx))
    (L := 2) (by norm_num) hB
    (hgradient.mono fun i hi x hx => by simpa only [one_add_one_eq_two] using (hi x hx).1)
    δ hδzero hclose hEB
end DifferentialGeometry
