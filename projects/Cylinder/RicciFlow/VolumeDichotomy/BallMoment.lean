/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Proposed
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Li–Wang's closed-ball moment implies the scalar sublevel moment

Published input: Li–Wang, *Heat kernel on Ricci shrinkers (II)*,
arXiv:2301.08430v1, Corollary 6.24, equation (6.13), first-to-last
inequality, specialized to dimension four and a fixed normalized model.
The source theorem assumes membership in M(A); this module does not prove
that hypothesis or the published curvature estimate. It makes the precise
fixed-model ball estimate an explicit input, and proves its conversion to
`LiWangMomentStatement`. Integrability is retained throughout.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Full Riemann curvature norm in the given metric. -/
def riemannNorm (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S g x 4 (metricRm04At g x))

/-- The dimension-four fixed-model consequence of (6.13), for a specified
center. This is a published input, not an asserted theorem of this project. -/
def LiWangBallMomentAt (g : SmoothRiemannianMetric I M) (p : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    IntegrableOn (fun x => riemannNorm g x ^ (2 - ε)) (riemannianClosedBallOf g p r)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x in riemannianClosedBallOf g p r, riemannNorm g x ^ (2 - ε)
      ∂riemannianVolumeMeasure I M g) ≤ C * r ^ (2 + 2 * ε)

/-- A single potential-minimum center with the published closed-ball estimate.
No entropy normalization or existence theorem for this input is implicit. -/
def LiWangBallMomentStatement (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ p : M, IsMinOn (f : M → ℝ) univ p ∧ LiWangBallMomentAt g p

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M]

/-- The actual normalized potential lower bound puts each nonnegative sublevel
inside a closed ball of radius 22 sqrt(1+t) about a minimum point. -/
theorem sublevel_subset_closedBall_at_minimum
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {p : M} (hp : IsMinOn (f : M → ℝ) univ p) {t : ℝ} (ht : 0 ≤ t) :
    {x | f x ≤ t} ⊆ riemannianClosedBallOf g p (22 * Real.sqrt (1 + t)) := by
  intro x hx
  change f x ≤ t at hx
  have hbound := normalizedGradientRicciSoliton_sq_distance_le_potential_of_isMinOn h hp x
  rw [hdim] at hbound
  norm_num only [Nat.cast_ofNat, mul_one] at hbound
  have hm0 : 0 ≤ max ((riemannianEDistOf g p x).toReal - 20) 0 := le_max_right _ _
  have hmd := le_max_left ((riemannianEDistOf g p x).toReal - 20) 0
  have hroot := Real.sq_sqrt ht
  have hroot0 := Real.sqrt_nonneg t
  have hm : max ((riemannianEDistOf g p x).toReal - 20) 0 ≤ 2 * Real.sqrt t := by
    nlinarith
  have hroot1 : 1 ≤ Real.sqrt (1 + t) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
    have hpos := Real.sqrt_nonneg (1 + t)
    nlinarith
  have hmon : Real.sqrt t ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
  have hd : (riemannianEDistOf g p x).toReal ≤ 22 * Real.sqrt (1 + t) := by linarith
  change riemannianEDistOf g p x ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p x)]
  exact ENNReal.ofReal_le_ofReal hd

/-- Genuine conversion of the published full-curvature ball estimate into the
scalar-curvature potential-sublevel estimate used by the manuscript. -/
theorem liWangMoment_of_ballMoment
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hball : LiWangBallMomentStatement g f) : LiWangMomentStatement g f := by
  obtain ⟨p, hp, hball⟩ := hball
  intro ε hε hε1
  obtain ⟨C, hC, hbound⟩ := hball ε hε hε1
  have he : 0 ≤ 2 - ε := by linarith
  have h16 : 0 < (16 : ℝ) ^ (2 - ε) := Real.rpow_pos_of_pos (by norm_num) _
  have h22 : 0 < (22 : ℝ) ^ (2 + 2 * ε) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨16 ^ (2 - ε) * C * 22 ^ (2 + 2 * ε), mul_pos (mul_pos h16 hC) h22, ?_⟩
  intro t ht
  let r : ℝ := 22 * Real.sqrt (1 + t)
  have hr1 : 1 ≤ r := by
    have hs : 1 ≤ Real.sqrt (1 + t) := by
      have hsq := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
      have hpos := Real.sqrt_nonneg (1 + t)
      nlinarith
    dsimp [r]
    linarith
  obtain ⟨hInt, hB⟩ := hbound r hr1
  have hsub := sublevel_subset_closedBall_at_minimum g f h hdim hp ht
  have hsmall : IntegrableOn (fun x => riemannNorm g x ^ (2 - ε)) {x | f x ≤ t}
      (riemannianVolumeMeasure I M g) := hInt.mono_set hsub
  have hscal (x : M) : 0 ≤ metricScalarAt g x := normalizedGradientRicciSoliton_scalar_nonneg h x
  have hpoint (x : M) : metricScalarAt g x ^ (2 - ε) ≤
      16 ^ (2 - ε) * riemannNorm g x ^ (2 - ε) := by
    have hb := (le_abs_self (metricScalarAt g x)).trans (scalar_abs_le_rm g x)
    change metricScalarAt g x ≤ (Module.finrank ℝ E : ℝ)^2 * riemannNorm g x at hb
    rw [hdim] at hb
    norm_num only [Nat.cast_ofNat, OfNat.ofNat, pow_two] at hb
    have hn0 : 0 ≤ riemannNorm g x := Real.sqrt_nonneg _
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hn0]
    exact Real.rpow_le_rpow (hscal x) hb he
  have hmeas : AEStronglyMeasurable (fun x => metricScalarAt g x ^ (2 - ε))
      ((riemannianVolumeMeasure I M g).restrict {x | f x ≤ t}) :=
    ((Real.continuous_rpow_const he).comp (metricScalar_smooth g).continuous).aestronglyMeasurable
  have hscalarInt : IntegrableOn (fun x => metricScalarAt g x ^ (2 - ε)) {x | f x ≤ t}
      (riemannianVolumeMeasure I M g) :=
    (hsmall.const_mul (16 ^ (2 - ε))).mono_nonneg hmeas
      (ae_of_all _ (fun x => Real.rpow_nonneg (hscal x) _)) (ae_of_all _ hpoint)
  refine ⟨hscalarInt, ?_⟩
  have hR : r ^ (2 + 2 * ε) = 22 ^ (2 + 2 * ε) * (1 + t) ^ (1 + ε) := by
    dsimp [r]
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (show 0 ≤ 1 + t by linarith)]
    congr 2
    ring
  calc
    (∫ x in {x | f x ≤ t}, metricScalarAt g x ^ (2 - ε) ∂riemannianVolumeMeasure I M g)
        ≤ ∫ x in {x | f x ≤ t}, 16 ^ (2 - ε) * riemannNorm g x ^ (2 - ε)
          ∂riemannianVolumeMeasure I M g :=
      setIntegral_mono hscalarInt (hsmall.const_mul _) hpoint
    _ = 16 ^ (2 - ε) * (∫ x in {x | f x ≤ t}, riemannNorm g x ^ (2 - ε)
          ∂riemannianVolumeMeasure I M g) := integral_const_mul _ _
    _ ≤ 16 ^ (2 - ε) * (∫ x in riemannianClosedBallOf g p r, riemannNorm g x ^ (2 - ε)
          ∂riemannianVolumeMeasure I M g) := by
      apply mul_le_mul_of_nonneg_left _ h16.le
      exact setIntegral_mono_set hInt
        (ae_of_all _ (fun x => Real.rpow_nonneg (Real.sqrt_nonneg _) _))
        (ae_of_all _ (fun x hx => hsub hx))
    _ ≤ 16 ^ (2 - ε) * (C * r ^ (2 + 2 * ε)) := mul_le_mul_of_nonneg_left hB h16.le
    _ = (16 ^ (2 - ε) * C * 22 ^ (2 + 2 * ε)) * (1 + t) ^ (1 + ε) := by rw [hR]; ring

end RicciFlow.VolumeDichotomy
