/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MeasuredScalarCompactness

/-! Strong scalar convergence on finite observations for a limit that is
Lipschitz and bounded only on the observation. The same maps determine scalar
L2 errors, squared norms, graph laws and bounded continuous testing. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- A local Lipschitz limit with uniform scalar convergence on a fixed bounded
observation has strong scalar L2 convergence and the correct graph law through
the original weakly converging maps. The limit may be unbounded outside that
observation. -/
theorem scalar_convergence_of_uniform_limit_on_observation
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, Nonempty (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y) (hF : ∀ n, Measurable (F n))
    (ν : FiniteMeasure Y) (hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν))
    (S : Set Y) (hImage : ∀ n x, F n x ∈ S)
    (hcarry : ∀ᵐ y ∂(ν : Measure Y), y ∈ S)
    (u : Y → ℝ) (L C B : ℝ≥0)
    (hu : LipschitzOnWith L u S) (huC : ∀ y ∈ S, |u y| ≤ C)
    (f : ∀ n, X n → ℝ) (hfm : ∀ n, Measurable (f n))
    (hfB : ∀ n x, |f n x| ≤ B)
    (hconv : ∀ η > 0, ∀ᶠ n in atTop, ∀ x, |f n x - u (F n x)| < η) :
    (∀ n, Integrable (fun x => (f n x - u (F n x)) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (f n x - u (F n x)) ^ 2 ∂(σ n : Measure (X n)))
        atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x => f n x ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y))) ∧
      Tendsto (fun n => (σ n).map (fun x => (F n x, f n x))) atTop
        (𝓝 (ν.map (fun y => (y, u y)))) ∧
      ∀ ψ : Y →ᵇ ℝ, Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n)))
        atTop (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y))) := by
  classical
  have hS : S.Nonempty := ⟨F 0 (Classical.choice (inferInstance : Nonempty (X 0))), hImage _ _⟩
  obtain ⟨g, hg, hgC, hge⟩ := exists_bounded_lipschitz_approximation_of_additive_error
    hS (fun x : S => u x) L C (show (0 : ℝ) ≤ 0 by rfl)
    (fun x y => by
      change u x ≤ u y + (L : ℝ) * dist x y + 0
      simpa only [add_zero, Set.domRestrict] using hu.to_restrict.le_add_mul x y)
    (fun x => huC x x.property)
  let φ : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C
    (fun y => hgC y)
  have heq (y : Y) (hy : y ∈ S) : φ y = u y :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (hge ⟨y, hy⟩))
  have heqF (n : ℕ) (x : X n) : φ (F n x) = u (F n x) := heq _ (hImage n x)
  have heqν : (φ : Y → ℝ) =ᵐ[(ν : Measure Y)] u := hcarry.mono (fun y hy => heq y hy)
  let ε (n : ℕ) := ⨆ x : X n, |f n x - φ (F n x)|
  have hbd (n : ℕ) : BddAbove (range fun x : X n => |f n x - φ (F n x)|) := by
    refine ⟨(B : ℝ) + C, ?_⟩
    rintro a ⟨x, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hfB n x) (hgC (F n x)))
  have herr (n : ℕ) (x : X n) : |f n x - φ (F n x)| ≤ ε n := le_ciSup (hbd n) x
  have hε0 (n : ℕ) : 0 ≤ ε n :=
    (abs_nonneg _).trans (herr n (Classical.choice (inferInstance : Nonempty (X n))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hconv (η / 2) (half_pos hη)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 n)]
    apply (ciSup_le fun x => ?_).trans_lt (half_lt_self hη)
    simpa only [heqF] using (hn x).le
  have hae (n : ℕ) : ∀ᵐ x ∂(σ n : Measure (X n)), |f n x - φ (F n x)| ≤ ε n :=
    Eventually.of_forall (herr n)
  obtain ⟨hei, he⟩ := FiniteMeasure.tendsto_integral_sq_error_of_tendsto_map_of_uniform_error
    σ F hF hweak φ f (fun n => (hfm n).aestronglyMeasurable) hε hae
  obtain ⟨hni, hn⟩ := FiniteMeasure.tendsto_integral_square_of_tendsto_map_of_uniform_error
    σ F hF hweak φ f (fun n => (hfm n).aestronglyMeasurable) hε hae
  have hsquare : (∫ y, φ y ^ 2 ∂(ν : Measure Y)) = ∫ y, u y ^ 2 ∂(ν : Measure Y) :=
    integral_congr_ae (heqν.mono (fun _ h => congrArg (fun a : ℝ => a ^ 2) h))
  let : Nonempty Y := ⟨F 0 (Classical.choice (inferInstance : Nonempty (X 0)))⟩
  have hmem (n : ℕ) : MemLp (f n) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (hfm n).aestronglyMeasurable B (Eventually.of_forall (hfB n))
  have hgraph := tendsto_graph_of_scalar_sq_error σ F hF ν hweak φ f hfm hmem he
  have hgraphEq : ν.map (fun y => (y, φ y)) = ν.map (fun y => (y, u y)) := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.map_congr (heqν.mono (fun y hy => by dsimp only; rw [hy]))
  refine ⟨?_, ?_, hni, ?_, ?_, ?_⟩
  · simpa only [heqF] using hei
  · simpa only [heqF] using he
  · simpa only [hsquare] using hn
  · simpa only [hgraphEq] using hgraph
  · intro ψ
    have ht := (FiniteMeasure.tendsto_integral_mul_test_of_tendsto_map_of_uniform_error
      σ F hF hweak φ ψ f (fun n => (hfm n).aestronglyMeasurable) hε hae).2
    have htest : (∫ y, φ y * ψ y ∂(ν : Measure Y)) = ∫ y, u y * ψ y ∂(ν : Measure Y) :=
      integral_congr_ae (heqν.mono (fun y hy => by dsimp only; rw [hy]))
    simpa only [htest] using ht

end RicciFlow.Analysis.Estimates
