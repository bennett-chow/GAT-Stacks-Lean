/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.RicciLargeSetPatches

/-! Relative bad volume implies metric density using actual Ricci comparison. -/

noncomputable section
open Bundle Manifold Set Filter _root_.MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian.BonnetMyers Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A relative bad-volume budget forces metric density at every buffered
point. The lower mass of each nearby ball is derived from Ricci comparison;
no absolute noncollapse or measurability of the retained set is assumed. -/
theorem exists_nearby_mem_of_ricci_bad_mass
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (o : M)
    {q r a ρ R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hρ : 0 < ρ) (hρone : ρ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {G : Set M}
    (hbad : let μ := riemannianVolumeMeasure I M g
      let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
        (2 / ρ) ^ Module.finrank ℝ E
      μ (riemannianBallOf g o R \ G) < μ (riemannianBallOf g o r) / ENNReal.ofReal D)
    {x : M} (hx : x ∈ riemannianBallOf g o r) (hbuffer : dist o x + ρ * r ≤ R) :
    ∃ y ∈ G ∩ riemannianBallOf g o R, dist x y < ρ * r := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / ρ) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hxo : dist x o < r := by
    change riemannianEDistOf g o x < ENNReal.ofReal r at hx
    rw [hedist, edist_lt_ofReal, dist_comm] at hx
    exact hx
  have hmass : μ (riemannianBallOf g o r) ≤
      ENNReal.ofReal D * μ (riemannianBallOf g x (ρ * r)) := by
    have hm := moving_ball_volume_le_scaledRicci_power g hg hq hRic x o
      (d := r) (r := ρ * r) (R := r) hr.le (by positivity) hr.le
      (by rw [hedist, edist_dist]; exact ENNReal.ofReal_le_ofReal hxo.le) (by nlinarith)
    apply hm.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hn1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hN : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hN0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by rw [← hN]; positivity
    have he : q * ((Module.finrank ℝ E : ℝ) - 1) * (r + r) ≤
        2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      rw [hN]
      nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
    have hratio : (r + r) / (ρ * r) = 2 / ρ := by field_simp; ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  have hlower : μ (riemannianBallOf g o r) / ENNReal.ofReal D ≤
      μ (riemannianBallOf g x (ρ * r)) := by
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hD))
      ENNReal.ofReal_ne_top).mpr
    exact hmass.trans_eq (mul_comm _ _)
  by_contra hno
  have hsub : riemannianBallOf g x (ρ * r) ⊆ riemannianBallOf g o R \ G := by
    intro y hy
    have hxy : dist x y < ρ * r := by
      change riemannianEDistOf g x y < ENNReal.ofReal (ρ * r) at hy
      rwa [hedist, edist_lt_ofReal] at hy
    have hyR : y ∈ riemannianBallOf g o R := by
      change riemannianEDistOf g o y < ENNReal.ofReal R
      rw [hedist, edist_lt_ofReal]
      exact lt_of_le_of_lt (dist_triangle o x y) (by linarith)
    exact ⟨hyR, fun hyG => hno ⟨y, ⟨hyG, hyR⟩, hxy⟩⟩
  exact (not_lt_of_ge (hlower.trans (measure_mono hsub))) hbad
end RicciFlow.Geometry
