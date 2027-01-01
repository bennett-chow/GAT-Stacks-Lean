/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAnchorPatch

/-! # Circle inequalities under spatial averaging -/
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
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The same spatial averages are smooth for small positive
radii on each compact interior. The line inequalities survive
averaging even for a discontinuous observable. -/
def nativeDiscSmoothMeanContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (ρ : Measure N) [Measure.IsAddHaarMeasure ρ]
    (π₀ : Measure N) (C : ℝ), nativeDiscLaw ρ π₀ C →
    ∀ (D : Set N) (V : N → ℝ), IsOpen D → Measurable V →
    (∀ K : Set N, IsCompact K → K ⊆ D →
      ∃ R M : ℝ, 0 < R ∧ ∀ p ∈ K, ∀ z ∈ Metric.ball p R,
        z ∈ D ∧ |V z| ≤ M ∧
        V p ≤ Real.circleAverage (fun a : ℂ => V (p + a • (z - p))) 0 1) →
    let A := fun (t : ℝ) x => ∫ w, V (x + t • w) ∂π₀
    ∀ K : Set N, IsCompact K → K ⊆ D →
      ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ t ∈ Ioo 0 δ, ∀ x ∈ K,
        |A t x| ≤ M ∧ ContDiffAt ℝ ∞ (A t) x ∧
        ∀ v : N, ∀ᶠ r in 𝓝[>] (0 : ℝ),
          0 ≤ Real.circleAverage (fun z : ℂ => A t (x + z • v) - A t x) 0 r

open Metric

private lemma translated_circle {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsProbabilityMeasure μ] (V : N → ℝ) (x v : N) (t r M : ℝ)
    (hm : Measurable V)
    (hs : ∀ᵐ w ∂μ, let p := x + t • w
      |V p| ≤ M ∧ (∀ θ : ℝ, |V (p + circleMap 0 r θ • v)| ≤ M) ∧
      V p ≤ Real.circleAverage (fun z : ℂ => V (p + z • v)) 0 r) :
    let A := fun y => ∫ w, V (y + t • w) ∂μ
    A x ≤ Real.circleAverage (fun z : ℂ => A (x + z • v)) 0 r := by
  intro A
  let ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let G := fun (w : N) (θ : ℝ) => V (x + t • w + circleMap 0 r θ • v)
  have hν : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hc : Continuous (fun a : N × ℝ => x + t • a.1 + circleMap 0 r a.2 • v) :=
    (continuous_const.add (continuous_const.smul continuous_fst)).add
      (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)
  have hi : Integrable (Function.uncurry G) (μ.prod ν) := by
    refine Integrable.of_bound (hm.comp hc.measurable).aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with a ha
    exact (Real.norm_eq_abs _).trans_le (ha.2.1 a.2)
  have hx : Integrable (fun w => V (x + t • w)) μ :=
    Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable M
      (hs.mono fun w hw => (Real.norm_eq_abs _).trans_le hw.1)
  let B := fun w => Real.circleAverage (fun z : ℂ => V (x + t • w + z • v)) 0 r
  have hb : Integrable B μ := by
    simp only [B, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul]
    exact hi.integral_prod_left.const_mul _
  refine (integral_mono_ae hx hb (hs.mono fun _ hw => hw.2.2)).trans_eq ?_
  simp only [B, A, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul]
  rw [integral_const_mul, integral_integral_swap (f := G) hi]
  simp only [ν, G, add_right_comm x (t • _)]

private lemma smooth_center {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] [MeasurableSpace N] [BorelSpace N]
    (ρ : Measure N) [Measure.IsAddHaarMeasure ρ] (μ : Measure N) (C : ℝ)
    (hl : nativeDiscLaw ρ μ C) (V : N → ℝ) (x : N) (t R M : ℝ)
    (ht : t ∈ Ioo 0 R) (hm : Measurable V) (hb : ∀ z ∈ ball x R, |V z| ≤ M) :
    ContDiffAt ℝ ∞ (fun y => ∫ w, V (y + t • w) ∂μ) x := by
  have hi : IntegrableOn V (ball x R) ρ := by
    have hfin : IsFiniteMeasure (ρ.restrict (ball x R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact Integrable.of_bound hm.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_ball).mono fun z hz =>
        (Real.norm_eq_abs _).trans_le (hb z hz))
  have hs := (hl.2.2.2.2.2.2 x R (fun _ => 1) (fun _ _ => analyticAt_const)
    ⟨x, mem_ball_self (ht.1.trans ht.2), one_ne_zero⟩).1 V hm hi
  let U := {a : N × ℂ | a.2 ≠ 0 ∧ dist a.1 x + ‖a.2‖ < R}
  have ho : IsOpen U := (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt ((continuous_fst.dist continuous_const).add continuous_snd.norm)
      continuous_const)
  have ha : (x, (t : ℂ)) ∈ U := by
    exact ⟨Complex.ofReal_ne_zero.mpr ht.1.ne', by simpa [abs_of_pos ht.1] using ht.2⟩
  have hd : ContDiffAt ℝ ∞ (fun y : N => (y, (t : ℂ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have he := (hs.contDiffAt (ho.mem_nhds ha)).comp x hd
  exact he

private lemma scale_circle {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (V : N → ℝ) (p v : N) (r : ℝ) :
    Real.circleAverage (fun a : ℂ => V (p + a • ((p + (r : ℂ) • v) - p))) 0 1 =
      Real.circleAverage (fun z : ℂ => V (p + z • v)) 0 r := by
  simp only [Real.circleAverage_def, circleMap_zero, add_sub_cancel_left, Complex.ofReal_one,
    one_mul, smul_smul, mul_comm (r : ℂ)]

/-- Enlarge the compact set before moving the circle center.
Only bounded function values enter the angular interchange. -/
theorem native_disc_smooth_mean : nativeDiscSmoothMeanContract := by
  intro N _ _ _ _ _ ρ _ μ C hl D V ho hm hK A K hk hkd
  have hμ : IsProbabilityMeasure μ := hl.2.1
  obtain ⟨s, hs, hsub⟩ := hk.exists_cthickening_subset_open ho hkd
  obtain ⟨R, M, hR, hb⟩ := hK _ hk.cthickening hsub
  refine ⟨min s R, max M 0, lt_min hs hR, le_max_right _ _, ?_⟩
  intro t ht x hx
  have ht' := lt_min_iff.mp ht.2
  have hw : ∀ᵐ w ∂μ, x + t • w ∈ cthickening s K := by
    filter_upwards [hl.2.2.2.1] with w h
    apply closedBall_subset_cthickening hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le h.le).trans ht'.1.le
  have hx' : x ∈ cthickening s K := closedBall_subset_cthickening hx s (mem_closedBall_self hs.le)
  have hd : ContDiffAt ℝ ∞ (A t) x := smooth_center ρ μ C hl V x t R M ⟨ht.1, ht'.2⟩ hm
    (fun z hz => (hb x hx' z hz).2.1)
  have hval (p) (hp : p ∈ cthickening s K) := (hb p hp p (mem_ball_self hR)).2.1
  refine ⟨?_, hd, ?_⟩
  · rw [← Real.norm_eq_abs]
    have hi : ‖A t x‖ ≤ M * μ.real univ := norm_integral_le_of_norm_le_const
      (hw.mono fun w h => (Real.norm_eq_abs _).trans_le (hval _ h))
    simpa only [probReal_univ, mul_one] using hi.trans (mul_le_mul_of_nonneg_right
      (le_max_left M 0) (measureReal_nonneg))
  intro v
  have hzero : x + (0 : ℂ) • v = x := by simp
  have hc := (native_disc_metric (A t) x v 0 (by
    rw [hzero]
    exact hd.of_le (by simp))).1
  obtain ⟨b, hb', hc'⟩ := Metric.eventually_nhds_iff_ball.mp (hc.eventually (by norm_num))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖v‖ < R := by
    have hl' : Tendsto (fun r : ℝ => r * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left
        nhdsWithin_le_nhds
      simpa using hid.mul_const ‖v‖
    exact hl'.eventually (gt_mem_nhds hR)
  filter_upwards [Ioo_mem_nhdsGT hb', hsmall] with r hr hrv
  have hi : CircleIntegrable (fun z : ℂ => A t (x + z • v)) 0 r := by
    apply ContinuousOn.circleIntegrable hr.1.le
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) b := mem_ball.mpr ((mem_sphere.mp hz).trans_lt hr.2)
    exact (hc' z hz').continuousAt.continuousWithinAt
  rw [Real.circleAverage_fun_sub hi (circleIntegrable_const _ _ _), Real.circleAverage_const]
  apply sub_nonneg.mpr
  refine translated_circle μ V x v t r M hm ?_
  filter_upwards [hw] with w hp
  let p := x + t • w
  have hm' (z : ℂ) (hz : ‖z‖ = r) : p + z • v ∈ ball p R := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hz]
  refine ⟨hval p hp, fun θ => (hb p hp _ (hm' _ ?_)).2.1, ?_⟩
  · rw [norm_circleMap_zero, abs_of_pos hr.1]
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  exact (hb p hp _ (hm' _ he)).2.2.trans_eq (scale_circle V p v r)

end DifferentialGeometry.PDE.RicciFlow
end
