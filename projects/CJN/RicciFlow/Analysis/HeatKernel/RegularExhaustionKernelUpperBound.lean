/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseBound

/-!
# Quantitative upper bounds for the actual complete exhaustion kernel

The constructed density satisfies the local mean-value estimate. Applying the
actual L2 point-evaluation bound to its Riesz row controls the row norm; the
half-time inner-product formula gives a pointwise kernel upper bound.
The explicit factors retain the volume and time dependence. This bound has
no off-diagonal Gaussian factor; the full kernel Gaussian theorem is separate.
-/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

variable [ConnectedSpace M] [T2Space (TangentBundle I M)]
omit [T2Space (TangentBundle I M)] in
theorem regularExhaustionHeatDensity_mean_value
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (o x : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m : ℝ)))
    {a τ b p : ℝ} (ha : 0 < a) (haτ : a < τ) (hτb : τ ≤ b) (hp : 2 ≤ p) :
    ∀ t ∈ Ioo τ b, ∀ y ∈ riemannianBallOf g o (1 / 4),
      regularExhaustionHeatDensity I g t x y ≤ localRicciNormedMoserBoundFactor g o a τ p *
        (∫ s in a..b, ∫ z in riemannianBallOf g o (1 / 2),
          regularExhaustionHeatDensity I g s x z ^ p ∂riemannianVolumeMeasure I M g) ^ (1 / p) := by
  have hdim : Module.finrank ℝ (MorseModel (m + 1)) = m + 1 := by
    simp only [MorseModel, Module.finrank_pi, Fintype.card_fin]
  apply local_ricci_normed_nonnegative_heat_mean_value g hg (by omega) o
    (by simpa only [hdim, Nat.add_sub_cancel] using hRic) isOpen_Ioi
    (regularExhaustionHeatDensity_joint_smooth I g x)
    (fun t ht y => (regularExhaustionHeatDensity_strict_pos I g t ht x y).le)
    haτ hτb hp (fun t ht => ha.trans_le ht.1)
  intro t ht y
  exact (regularExhaustionHeatDensity_heat_equation I g t (ha.trans_le ht.1) x y).deriv.le

theorem regularExhaustionHeatRow_norm_bound
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m : ℝ)))
    {a τ b t : ℝ} (ha : 0 < a) (haτ : a < τ) (hτb : τ ≤ b)
    (ht : t ∈ Ioo τ b) (x : M) (hx : x ∈ riemannianBallOf g o (1 / 4)) :
    ‖regularExhaustionHeatRow I g t (ha.trans (haτ.trans ht.1)) x‖ ≤
      localRicciNormedMoserBoundFactor g o a τ 2 * Real.sqrt (b - a) := by
  let ht0 := ha.trans (haτ.trans ht.1)
  let Q := regularExhaustionHeatRow I g t ht0 x
  have H := regularExhaustionHeatFunction_pointwise_bound I g hg hm o hRic Q ha haτ hτb
    t ht x hx
  rw [regularExhaustionHeatFunction_pos I g t ht0,
    ← regularExhaustionHeatRow_inner I g t ht0 x Q] at H
  change |inner ℝ Q Q| ≤ _ at H
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (sub_nonneg.mpr (haτ.le.trans hτb)),
    Real.sqrt_sq (norm_nonneg Q)] at H
  have hC : 0 ≤ localRicciNormedMoserBoundFactor g o a τ 2 * Real.sqrt (b - a) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  change ‖Q‖ ≤ _
  rcases (norm_nonneg Q).eq_or_lt with hQ | hQ
  · simpa only [← hQ] using hC
  · apply (mul_le_mul_iff_right₀ hQ).mp
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using H

theorem regularExhaustionHeatDensity_upper_bound
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (t : ℝ) (ht : 0 < t) (x y : M)
    (hRicx : ricciBoundedBelowOn g (riemannianBallOf g x 2) (-(m : ℝ)))
    (hRicy : ricciBoundedBelowOn g (riemannianBallOf g y 2) (-(m : ℝ))) :
    regularExhaustionHeatDensity I g t x y ≤
      localRicciNormedMoserBoundFactor g x (t / 8) (t / 4) 2 *
        localRicciNormedMoserBoundFactor g y (t / 8) (t / 4) 2 * (7 * t / 8) := by
  have ha : 0 < t / 8 := by positivity
  have hat : t / 8 < t / 4 := by linarith
  have htb : t / 4 ≤ t := by linarith
  have hmid : t / 2 ∈ Ioo (t / 4) t := by constructor <;> linarith
  have hcenter (z : M) : z ∈ riemannianBallOf g z (1 / 4) := by
    change riemannianEDistOf g z z < ENNReal.ofReal (1 / (4 : ℝ))
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hx := regularExhaustionHeatRow_norm_bound I g hg hm x hRicx ha hat htb hmid x (hcenter x)
  have hy := regularExhaustionHeatRow_norm_bound I g hg hm y hRicy ha hat htb hmid y (hcenter y)
  rw [regularExhaustionHeatDensity_pos I g t ht]
  change inner ℝ (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x)
    (regularExhaustionHeatRow I g (t / 2) (half_pos ht) y) ≤ _
  apply (real_inner_le_norm _ _).trans
  have H := mul_le_mul hx hy (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have heq :
      (localRicciNormedMoserBoundFactor g x (t / 8) (t / 4) 2 * Real.sqrt (t - t / 8)) *
      (localRicciNormedMoserBoundFactor g y (t / 8) (t / 4) 2 * Real.sqrt (t - t / 8)) =
      localRicciNormedMoserBoundFactor g x (t / 8) (t / 4) 2 *
        localRicciNormedMoserBoundFactor g y (t / 8) (t / 4) 2 * (7 * t / 8) := by
    have hsq := Real.sq_sqrt (show 0 ≤ t - t / 8 by linarith)
    calc
      _ = localRicciNormedMoserBoundFactor g x (t / 8) (t / 4) 2 *
          localRicciNormedMoserBoundFactor g y (t / 8) (t / 4) 2 *
          Real.sqrt (t - t / 8) ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  exact H.trans_eq heq

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
