/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularExhaustionResolventUpperBound
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernel

/-!
# The actual exhaustion heat semigroup preserves constant upper bounds

Canonical Euler powers preserve each nonnegative upper bound. Operator-norm
convergence transfers this to the C0 heat semigroup; full support then gives the
pointwise bound for its unique smooth representative.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionHeat_le_const (t : ℝ) (ht : 0 < t) (F : L2)
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, regularExhaustionHeat I g t ht F x ≤ c := by
  have hpow (τ : ℝ) (hτ : 0 < τ) (k : ℕ) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        (regularExhaustionResolvent I g τ hτ ^ k) F x ≤ c := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact regularExhaustionResolvent_le_const I g τ hτ _ hc ih
  apply (Lp.isClosed_ae_le_const c hc).mem_of_tendsto
    (((continuous_id.clm_apply continuous_const).tendsto _).comp
      (tendsto_regularExhaustionHeat_euler I g t ht))
  exact Eventually.of_forall fun j => hpow (t / (2 : ℝ) ^ j) (by positivity) (2 ^ j)

theorem regularExhaustionHeatSemigroup_le_const (t : ℝ) (ht : 0 ≤ t) (F : L2)
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, regularExhaustionHeatSemigroup I g t F x ≤ c := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [(regularExhaustionHeatSemigroup I g).apply_zero]
    exact hF
  rw [regularExhaustionHeatSemigroup_apply_pos I g ht]
  exact regularExhaustionHeat_le_const I g t ht F hc hF

theorem regularExhaustionSmoothHeat_le_const (t : ℝ) (ht : 0 < t) (F : L2)
    {c : ℝ} (hc : 0 ≤ c) (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≤ c) (x : M) :
    regularExhaustionSmoothHeat I g t ht F x ≤ c := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have ha : ∀ᵐ y ∂μ, regularExhaustionSmoothHeat I g t ht F y ≤ c := by
    filter_upwards [regularExhaustionSmoothHeat_ae I g t ht F,
      regularExhaustionHeatSemigroup_le_const I g t ht.le F hc hF] with y hy hn
    exact hy ▸ hn
  have heq := Measure.eq_of_ae_eq (ha.mono fun y hy => max_eq_right hy)
    ((regularExhaustionSmoothHeat I g t ht F).contMDiff.continuous.max continuous_const)
    continuous_const
  exact max_eq_right_iff.mp (congrFun heq x)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
