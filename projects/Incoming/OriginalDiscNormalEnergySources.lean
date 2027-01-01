/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalEnergy
import OriginalDiscAffineCeilingSources

/-! # Pointwise logarithmic energy at divisor crossings -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
namespace DifferentialGeometry.PDE.RicciFlow

/-- On the complement of the divisor, estimate the full
logarithm, including a smooth local remainder, at once. -/
def nativeDiscCrossingEnergyContract : Prop :=
  ∀ (n : ℕ) (B : Semipositive.Field (n + 1)) (R : ℝ), 0 < R →
    SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B →
    ∀ (s : Finset (Fin (n + 2))) (u : Model (n + 2) → ℝ),
      ContDiffOn ℝ ∞ u (Metric.ball 0 (2 * R)) →
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n) →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
        (∀ i ∈ s, coord n i x ≠ 0) →
          weightedEnergy (fieldWeight B) (fun y => u y + totalLog n s y) x ≤ C

open private swapReal fieldWeight_swap weightedPair_swap semipositiveGeometry_swap
  weightedPair_finset_bound weightedPair_abs_bound contDiffOn_fderiv_local
  from RicciFlow.Analysis.Complex.CoordinateNormalCrossingCapacity
open private contDiffOn_weightedTrace contDiffOn_wedge
  from RicciFlow.Analysis.Complex.CoordinateLogMass

private lemma local_energy_bound {n : ℕ} (B : Semipositive.Field (n + 1))
    (R : ℝ) (hR : 0 < R) (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (u : Model (n + 2) → ℝ) (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 (2 * R))) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R,
      weightedEnergy (fieldWeight B) u x ≤ C := by
  let Ω : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  have hd := contDiffOn_fderiv_local (U := Ω) hu
  have ht : ContDiffOn ℝ ∞ (weightedEnergy (fieldWeight B) u) Ω := by
    apply contDiffOn_const.mul
    apply contDiffOn_weightedTrace (contDiffOn_fieldWeight hB.1)
    apply contDiffOn_wedge
    · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 2)) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hd
    · exact (dCMap (n + 2)).contDiff.comp_contDiffOn hd
  have hi : Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  obtain ⟨C, hc⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (ht.continuousOn.mono hi)
  exact ⟨C, fun x hx => (le_abs_self _).trans (hc x hx)⟩

private lemma coord_diff {n : ℕ} (i : Fin (n + 2)) (x : Model (n + 2))
    (hx : coord n i x ≠ 0) :
    DifferentiableAt ℝ (logLimit (coord n i) (fun _ => 0)) x := by
  have hd := ((((coord n i).restrictScalars ℝ).hasFDerivAt (x := x)).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).neg.differentiableAt
  have he : logLimit (coord n i) (fun _ => 0) =
      fun y => -Real.log (‖coord n i y‖ ^ 2) := by
    funext y
    simp only [logLimit, weightedNorm, neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq]
  rw [he]
  exact hd

private lemma coord_estimate {n : ℕ} {B : Semipositive.Field (n + 1)}
    {R : ℝ} (hR : 0 < R)
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (i : Fin (n + 2))
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (RankMass.complexGram (tangentBilinear (swappedField B i x))).rank ≤ n) :
    ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Model (n + 2)) R, coord n i x ≠ 0 →
      weightedEnergy (fieldWeight B) (logLimit (coord n i) (fun _ => 0)) x ≤ C := by
  obtain ⟨C, _, hc⟩ := (native_disc_normal_energy n (swappedField B i)).2 R hR
    (semipositiveGeometry_swap hB i) hr
  refine ⟨C, ?_⟩
  intro x hx hi
  let y := swapCoord n i x
  have hy : swapCoord n i y = x := swapCoord_involutive i x
  have hxy : coordinate n y ≠ 0 := by rw [← coord_swapCoord i y, hy]; exact hi
  have hcy : y ∈ Metric.closedBall (0 : Model (n + 2)) R := by
    simpa only [y, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  let f := logLimit (coord n i) (fun _ => 0)
  have he : rawLog n = f ∘ swapCoord n i := by
    funext z
    simp only [f, Function.comp_apply, rawLog, logLimit, weightedNorm, neg_zero, Real.exp_zero,
      one_mul, Complex.normSq_eq_norm_sq, coord_swapCoord]
  have hd : fderiv ℝ (rawLog n) y = (fderiv ℝ f x).comp (swapReal n i) := by
    rw [he]
    have hf : DifferentiableAt ℝ f (swapCoord n i y) := by
      rw [hy]
      exact coord_diff i x hi
    have e := (hf.hasFDerivAt.comp y (swapReal n i).hasFDerivAt).fderiv
    rw [hy] at e
    exact e
  have h := hc y hcy hxy
  rw [weightedEnergy, hd, fieldWeight_swap, weightedPair_swap, hy] at h
  exact h

private lemma sum_estimate {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * (weightedPair T p p + weightedPair T q q) := by
  have h := (le_abs_self _).trans (weightedPair_abs_bound hT p q)
  have h' := (le_abs_self _).trans (weightedPair_abs_bound hT q p)
  simp only [weightedPair_add_left, weightedPair_add_right]
  linarith only [h, h']

/-- Each branch is bounded using its own transverse coordinate.
The cross terms cost only the cardinality of the finite set. -/
theorem native_disc_crossing_energy : nativeDiscCrossingEnergyContract := by
  intro n B R hR hB s u hu hr
  obtain ⟨D, hd⟩ := local_energy_bound B R hR hB u hu
  choose! C hc using fun i (hi : i ∈ s) => coord_estimate hR hB i (hr i hi)
  let M := 2 * (D + (s.card : ℝ) * ∑ i ∈ s, C i)
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx hx'
  have hxo : x ∈ Metric.ball (0 : Model (n + 2)) (2 * R) :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hT := positiveWeight_field (B := B)
    (hB.2.1 x hxo) (hB.2.2.1 x hxo) (hB.2.2.2 x hxo)
  let a := fun i => logLimit (coord n i) (fun _ => 0)
  have ha (i) (hi : i ∈ s) : DifferentiableAt ℝ (a i) x := coord_diff i x (hx' i hi)
  have hu' := (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hxo)).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => u y + totalLog n s y) x =
      fderiv ℝ u x + ∑ i ∈ s, fderiv ℝ (a i) x := by
    exact (hu'.hasFDerivAt.add (HasFDerivAt.fun_sum fun i hi => (ha i hi).hasFDerivAt)).fderiv
  unfold weightedEnergy
  rw [he]
  apply le_trans _ (le_max_right 1 M)
  apply (sum_estimate hT _ _).trans
  refine mul_le_mul_of_nonneg_left (add_le_add (hd x hx) ?_) (by norm_num)
  apply (weightedPair_finset_bound hT s (fun i => fderiv ℝ (a i) x)).trans
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hc i hi x hx (hx' i hi))
    (by positivity)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_crossing_energy))

end DifferentialGeometry.PDE.RicciFlow
end
