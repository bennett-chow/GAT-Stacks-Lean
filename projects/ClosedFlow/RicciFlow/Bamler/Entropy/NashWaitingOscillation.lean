/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Spatial Nash oscillation after an actual waiting interval

An actual compact Ricci flow defined from `t - 4ρ²` to `t` supplies the
scalar lower bound at the entropy reference `t - ρ²`. The actual same-kernel
Nash Lipschitz estimate then has dimensional coefficient `sqrt(2n/3)/ρ`.
On the terminal metric ball of radius `ρ` this gives oscillation at most
`sqrt(2n/3)`, without a supplied scalar or target-energy hypothesis.

This is the spatial comparison step in Bamler I, arXiv:2008.07093v3,
`Thm_NLC`. Only the later reference slice needs the derived scalar bound;
no uniform scalar lower bound is asserted at the oldest physical face.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual terminal metric controls original-reference Nash entropy
after the four-scale waiting interval. The earlier compact slice produces
the reference-slice scalar bound; no scalar or energy input is assumed. -/
theorem pointedNashEntropy_lipschitz_of_waiting_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hρ : 0 < ρ) (hpast : a ≤ t - 4 * ρ ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) :
    letI := (S.family.metric t).toPseudoMetricSpace
    LipschitzWith
      ⟨Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) / ρ,
        div_nonneg (Real.sqrt_nonneg _) hρ.le⟩
      (pointedNashEntropy S.family.metric K (t - ρ ^ 2) t) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
  have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hwait : t - 4 * ρ ^ 2 < t - ρ ^ 2 := by linarith only [hρsq]
  have hst : t - ρ ^ 2 < t := by linarith only [hρsq]
  have has : a ≤ t - ρ ^ 2 := hpast.trans hwait.le
  have hR (y : M) :
      -(Module.finrank ℝ E : ℝ) / (6 * ρ ^ 2) ≤
        metricScalarAt (S.family.metric (t - ρ ^ 2)) y := by
    have h := scalar_lower_bound_from_earlier_slice S hS hwait
      (fun q hq => hcarrier ⟨hpast.trans hq.1, hq.2.trans (hst.le.trans htb)⟩)
      (fun q hq => hflow ⟨hpast.trans_lt hq.1, hq.2.trans_le (hst.le.trans htb)⟩) y
    rw [show 2 * ((t - ρ ^ 2) - (t - 4 * ρ ^ 2)) = 6 * ρ ^ 2 by ring] at h
    exact h.le
  have hl := pointedNashEntropy_lipschitz S hS hK hg hflow hcarrier
    has hst htb hn (-(Module.finrank ℝ E : ℝ) / (6 * ρ ^ 2)) hR
  have hcoefficient :
      (Module.finrank ℝ E : ℝ) / (2 * (t - (t - ρ ^ 2))) -
          (-(Module.finrank ℝ E : ℝ) / (6 * ρ ^ 2)) =
        (2 * (Module.finrank ℝ E : ℝ) / 3) / ρ ^ 2 := by
    rw [sub_sub_cancel]
    field_simp [hρ.ne']
    ring
  simpa only [hcoefficient,
    Real.sqrt_div (show 0 ≤ 2 * (Module.finrank ℝ E : ℝ) / 3 by positivity),
    Real.sqrt_sq hρ.le] using hl

/-- On the actual terminal ball, original-reference pointed Nash entropy
oscillates by at most the dimensional constant `sqrt(2n/3)`. No lower scalar
bound is assumed at any physical time, including the oldest slab face. -/
theorem abs_pointedNashEntropy_sub_le_on_ball_of_waiting_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hρ : 0 < ρ) (hpast : a ≤ t - 4 * ρ ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {x y : M}
    (hy : y ∈ riemannianBallOf (S.family.metric t) x ρ) :
    |pointedNashEntropy S.family.metric K (t - ρ ^ 2) t y -
      pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x| ≤
        Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) := by
  let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
  have hl := pointedNashEntropy_lipschitz_of_waiting_time S hS hK hg hflow hcarrier
    hρ hpast htb hn
  have hh := hl.dist_le_mul x y
  change |pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x -
      pointedNashEntropy S.family.metric K (t - ρ ^ 2) t y| ≤
    (Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) / ρ) *
      (riemannianEDistOf (S.family.metric t) x y).toReal at hh
  have hd : (riemannianEDistOf (S.family.metric t) x y).toReal < ρ := by
    change edist x y < ENNReal.ofReal ρ at hy
    exact edist_lt_ofReal.mp hy
  calc
    _ = |pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x -
        pointedNashEntropy S.family.metric K (t - ρ ^ 2) t y| := abs_sub_comm _ _
    _ ≤ (Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) / ρ) *
        (riemannianEDistOf (S.family.metric t) x y).toReal := hh
    _ ≤ (Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) / ρ) * ρ :=
      mul_le_mul_of_nonneg_left hd.le (div_nonneg (Real.sqrt_nonneg _) hρ.le)
    _ = Real.sqrt (2 * (Module.finrank ℝ E : ℝ) / 3) := div_mul_cancel₀ _ hρ.ne'

end RicciFlow.Bamler.Entropy
