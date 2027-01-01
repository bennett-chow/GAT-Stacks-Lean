/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.ParameterDerivative
import RicciFlow.VolumeDichotomy.ClosedClockPotentialValue
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import DifferentialGeometry.Geometry.Metric.ParameterDerivative

/-! # Actual native clock derivatives, including zero-dimensional charts -/
noncomputable section
open Set Filter Manifold Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

private theorem chart_density_positive {J : Set ℝ} (S : MetricFlowPair J)
    (ord : S.times.OrdConnected) (φ : S.flow.RegularChart) (z : ℝ × φ.Carrier)
    (hz : z.1 ∈ interior φ.times) :
    0 < pullFun φ id (nonterminalDensity ord S.conjugate) z := by
  have H := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨s, hls, hst⟩ := exists_between hl
  obtain ⟨q, htq, hqr⟩ := exists_between hr
  simp only [SmoothConvergence.pullFun, dite_eq_left (interior_subset hz), id_eq]
  exact nonterminalDensity_pos_of_mem_regularPart S ord
    ⟨φ, mem_nhdsWithin_of_mem_nhds H, (z.2, ⟨z.1, interior_subset hz⟩), rfl⟩
    ⟨s, φ.times_subset (sub ⟨hls, hst.trans hr⟩), hst⟩
    ⟨q, φ.times_subset (sub ⟨hl.trans htq, hqr⟩), htq⟩

/-- The actual age-weighted normalized density potential is jointly smooth
at strict-interior native chart times. No positive chart dimension is assumed. -/
theorem native_age_weighted_clock_joint_smooth {J : Set ℝ} (S : MetricFlowPair J)
    (ord : S.times.OrdConnected) (negative : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (n : ℕ) (W : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × φ.Carrier => ageWeightedClockPotentialValue n W z.1
        (pullFun φ id (nonterminalDensity ord S.conjugate) z))
      {z | z.1 ∈ interior φ.times} := by
  have density := closedRegularChart_density_smooth_on_interior ord S.conjugate φ
  intro z hz
  have pos := chart_density_positive S ord φ z hz
  have age : 0 < 4 * Real.pi * (0 - z.1) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr (negative (φ.times_subset (interior_subset hz))))
  have logDensity := (Real.contDiffAt_log.mpr pos.ne').comp_contMDiffWithinAt (density z hz)
  have ageSmooth : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun p : ℝ × φ.Carrier => 4 * Real.pi * (0 - p.1))
      {p | p.1 ∈ interior φ.times} z :=
    contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
  have logAge := (Real.contDiffAt_log.mpr age.ne').comp_contMDiffWithinAt
    (f := fun p : ℝ × φ.Carrier => 4 * Real.pi * (0 - p.1)) ageSmooth
  exact (contMDiffWithinAt_const.sub contMDiffWithinAt_fst).mul
    ((logDensity.neg.sub (contMDiffWithinAt_const.mul logAge)).sub contMDiffWithinAt_const)

/-- At every point of the native chart the literal fixed-spatial-coordinate
clock is differentiable, including points of any exceptional radius locus. -/
theorem native_age_weighted_clock_differentiableAt {J : Set ℝ} (S : MetricFlowPair J)
    (ord : S.times.OrdConnected) (negative : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (n : ℕ) (W : ℝ) {q : ℝ}
    (hq : q ∈ interior φ.times) (y : φ.Carrier) :
    DifferentiableAt ℝ (fun s => ageWeightedClockPotentialValue n W s
      (pullFun φ id (nonterminalDensity ord S.conjugate) (s,y))) q := by
  have op : IsOpen {z : ℝ × φ.Carrier | z.1 ∈ interior φ.times} :=
    isOpen_interior.preimage continuous_fst
  have joint := (native_age_weighted_clock_joint_smooth S ord negative φ n W).contMDiffAt
    (op.mem_nhds (show (q,y) ∈ {z | z.1 ∈ interior φ.times} from hq))
  exact ((joint.comp q (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt).differentiableAt
    (by simp)

/-- The derivative with respect to the native chart clock varies continuously
with its spatial point. The native density, pole and normalization are unchanged. -/
theorem native_age_weighted_clock_derivative_continuous {J : Set ℝ} (S : MetricFlowPair J)
    (ord : S.times.OrdConnected) (negative : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (n : ℕ) (W : ℝ) {q : ℝ}
    (hq : q ∈ interior φ.times) :
    Continuous (fun y : φ.Carrier => deriv (fun s => ageWeightedClockPotentialValue n W s
      (pullFun φ id (nonterminalDensity ord S.conjugate) (s,y))) q) := by
  have op : IsOpen {z : ℝ × φ.Carrier | z.1 ∈ interior φ.times} :=
    isOpen_interior.preimage continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro y
  have joint := (native_age_weighted_clock_joint_smooth S ord negative φ n W).contMDiffAt
    (op.mem_nhds (show (q,y) ∈ {z | z.1 ∈ interior φ.times} from hq))
  exact (contMDiffAt_deriv_fst joint).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

end RicciFlow.VolumeDichotomy.Closing
