/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricScalarCompactness
import RicciFlow.Analysis.Estimates.ScalarGraphRecovery
import RicciFlow.MeasureTheory.Integral.ScalarUniformApproximation

/-! Strong scalar compactness along the same measured distance maps. The scalar
limit is constructed, and weak convergence of the finite observations supplies
L2 convergence, norm convergence, joint graph laws and bounded continuous testing.
These conclusions do not identify a limiting weak gradient or Dirichlet energy. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

private theorem exists_uniform_error_sequence
    {X : ℕ → Type*} [∀ n, Nonempty (X n)] (e : ∀ n, X n → ℝ) {C : ℝ}
    (hb : ∀ n x, |e n x| ≤ C)
    (ht : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |e n x| < ε) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n x, |e n x| ≤ ε n := by
  let ε (n : ℕ) := ⨆ x : X n, |e n x|
  have hbd (n : ℕ) : BddAbove (range fun x : X n => |e n x|) :=
    ⟨C, by rintro a ⟨x, rfl⟩; exact hb n x⟩
  have he (n : ℕ) (x : X n) : |e n x| ≤ ε n := le_ciSup (hbd n) x
  have hε (n : ℕ) : 0 ≤ ε n := (abs_nonneg _).trans
    (he n (Classical.choice (inferInstance : Nonempty (X n))))
  refine ⟨ε, Metric.tendsto_nhds.mpr ?_, he⟩
  intro η hη
  filter_upwards [ht (η / 2) (half_pos hη)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε n)]
  exact (ciSup_le fun x => (hn x).le).trans_lt (half_lt_self hη)

/-- Bounded Lipschitz scalars have a subsequential limit through the original
measurable distance maps, with uniform and strong scalar L2 convergence and
convergence of the actual joint spatial-scalar laws. -/
theorem exists_measured_lipschitz_limit_along_distance_approximations
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, Nonempty (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set Y} (hScompact : IsCompact S)
    (F : ∀ n, X n → Y) (hFm : ∀ n, Measurable (F n))
    (hImage : ∀ n x, F n x ∈ S)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hdist : ∀ n x y, dist x y ≤ dist (F n x) (F n y) + δ n)
    (σ : ∀ n, FiniteMeasure (X n)) (ν : FiniteMeasure Y)
    (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν))
    (f : ∀ n, X n → ℝ) (L C : ℝ≥0) (hLip : ∀ n, LipschitzWith L (f n))
    (hbound : ∀ n x, |f n x| ≤ C) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (φ : Y →ᵇ ℝ),
      LipschitzWith L φ ∧ (∀ y, |φ y| ≤ C) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X (ι n), |f (ι n) x - φ (F (ι n) x)| < ε) ∧
      (∀ n, Integrable (fun x => (f (ι n) x - φ (F (ι n) x)) ^ 2)
        (σ (ι n) : Measure (X (ι n)))) ∧
      Tendsto (fun n => ∫ x, (f (ι n) x - φ (F (ι n) x)) ^ 2
        ∂(σ (ι n) : Measure (X (ι n)))) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x => f (ι n) x ^ 2) (σ (ι n) : Measure (X (ι n)))) ∧
      Tendsto (fun n => ∫ x, f (ι n) x ^ 2 ∂(σ (ι n) : Measure (X (ι n)))) atTop
        (𝓝 (∫ y, φ y ^ 2 ∂(ν : Measure Y))) ∧
      Tendsto (fun n => (σ (ι n)).map (fun x => (F (ι n) x, f (ι n) x))) atTop
        (𝓝 (ν.map (fun y => (y, φ y)))) ∧
      ∀ ψ : Y →ᵇ ℝ, Tendsto
        (fun n => ∫ x, f (ι n) x * ψ (F (ι n) x) ∂(σ (ι n) : Measure (X (ι n))))
        atTop (𝓝 (∫ y, φ y * ψ y ∂(ν : Measure Y))) := by
  obtain ⟨ι, hι, φ, hφ, hφC, hconv⟩ := exists_lipschitz_limit_along_distance_approximations
    hScompact F hImage δ hδ hδlim hdist f L C hLip hbound
  obtain ⟨ε, hε, herr⟩ := exists_uniform_error_sequence
    (fun n x => f (ι n) x - φ (F (ι n) x)) (C := 2 * (C : ℝ))
    (fun n x => (abs_sub _ _).trans (by linarith [hbound (ι n) x, hφC (F (ι n) x)])) hconv
  have hfm (n : ℕ) : Measurable (f n) := (hLip n).continuous.measurable
  have hw : Tendsto (fun n => (σ (ι n)).map (F (ι n))) atTop (𝓝 ν) :=
    hweak.comp hι.tendsto_atTop
  have hae (n : ℕ) : ∀ᵐ x ∂(σ (ι n) : Measure (X (ι n))),
      |f (ι n) x - φ (F (ι n) x)| ≤ ε n := Eventually.of_forall (herr n)
  obtain ⟨hei, he⟩ := FiniteMeasure.tendsto_integral_sq_error_of_tendsto_map_of_uniform_error
    (fun n => σ (ι n)) (fun n => F (ι n)) (fun n => hFm (ι n)) hw φ (fun n => f (ι n))
    (fun n => (hfm (ι n)).aestronglyMeasurable) hε hae
  obtain ⟨hni, hn⟩ := FiniteMeasure.tendsto_integral_square_of_tendsto_map_of_uniform_error
    (fun n => σ (ι n)) (fun n => F (ι n)) (fun n => hFm (ι n)) hw φ (fun n => f (ι n))
    (fun n => (hfm (ι n)).aestronglyMeasurable) hε hae
  let : Nonempty Y := ⟨F 0 (Classical.choice (inferInstance : Nonempty (X 0)))⟩
  have hmem (n : ℕ) : MemLp (f n) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (hfm n).aestronglyMeasurable C (Eventually.of_forall (hbound n))
  refine ⟨ι, hι, φ, hφ, hφC, hconv, hei, he, hni, hn, ?_, ?_⟩
  · exact tendsto_graph_of_scalar_sq_error (fun n => σ (ι n)) (fun n => F (ι n))
      (fun n => hFm (ι n)) ν hw φ (fun n => f (ι n)) (fun n => hfm (ι n))
      (fun n => hmem (ι n)) he
  · intro ψ
    exact (FiniteMeasure.tendsto_integral_mul_test_of_tendsto_map_of_uniform_error
      (fun n => σ (ι n)) (fun n => F (ι n)) (fun n => hFm (ι n)) hw φ ψ
      (fun n => f (ι n)) (fun n => (hfm (ι n)).aestronglyMeasurable) hε hae).2

end RicciFlow.Analysis.Estimates
