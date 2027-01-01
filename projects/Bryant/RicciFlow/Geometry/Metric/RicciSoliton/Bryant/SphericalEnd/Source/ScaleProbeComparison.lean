/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeObservation
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
import Mathlib.MeasureTheory.Integral.Prod

/-! # Stability of two-sample distances under a metric-flow comparison

Take two independent copies of the comparison coupling. Their marginals
are the two independent sample pairs. Two applications of the triangle
inequality bound the expected distance distortion by twice the cost of
one coupling. The comparison need not retain any particular time in
advance; the estimate holds at every one of its good times.
-/
open Set MeasureTheory
open scoped BoundedContinuousFunction NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
noncomputable section

/-- Evaluate the two independent samples after pushing a probability measure forward. -/
theorem probe_eq_integral_of_marginal
    {X : Type*} {T : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace T]
    (φ : ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) (q : Measure T)
    [IsProbabilityMeasure q] {p : T → X} (hp : Measurable p) (hm : q.map p = μ) :
    pairDistanceProbe φ c μ =
    ∫ z : T × T, φ (c * dist (p z.1) (p z.2)) ∂q.prod q := by
  let H : X × X →ᵇ ℝ := φ.compContinuous
    ⟨fun z => c * dist z.1 z.2, continuous_const.mul (continuous_fst.dist continuous_snd)⟩
  change (∫ z, H z ∂(μ : Measure X).prod μ) = _
  rw [← hm, Measure.map_prod_map _ _ hp hp,
    integral_map (hp.prodMap hp).aemeasurable H.continuous.aestronglyMeasurable]
  rfl

private theorem distance_distortion {X : Type*} [MetricSpace X] (a b a' b' : X) :
    |dist a a' - dist b b'| ≤ dist a b + dist a' b' := by
  have h₁ := dist_triangle a b b'
  have h₂ := dist_triangle a b' a'
  have h₃ := dist_triangle b a a'
  have h₄ := dist_triangle b a' b'
  rw [dist_comm b' a'] at h₂
  rw [dist_comm b a] at h₃
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Coupling stability with explicit constant, for isometric embeddings
into any common metric space. The only moment input is the actual ambient
transport cost bound of the coupling. -/
theorem abs_pairDistanceProbe_sub_le_of_coupling
    {X : Type*} {Y : Type*} {Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {e : X → Z} {e' : Y → Z} (he : Isometry e) (he' : Isometry e')
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (q : Measure (X × Y))
    (hq : q.IsCoupling μ ν) {r : ℝ} (hr : 0 ≤ r)
    (hcost : (∫⁻ z, edist (e z.1) (e' z.2) ∂q) ≤ ENNReal.ofReal r)
    (φ : ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ) :
    |pairDistanceProbe φ c μ - pairDistanceProbe φ c ν| ≤
      2 * (L : ℝ) * |c| * r := by
  let := hq.isProbabilityMeasure
  let d : X × Y → ℝ := fun z => dist (e z.1) (e' z.2)
  have hc : Continuous d := (he.continuous.comp continuous_fst).dist
    (he'.continuous.comp continuous_snd)
  have hnon : ∀ᵐ z ∂q, 0 ≤ d z := ae_of_all _ fun _ => dist_nonneg
  have hcost' : (∫⁻ z, ENNReal.ofReal (d z) ∂q) ≤ ENNReal.ofReal r := by
    simpa only [edist_dist, d] using hcost
  have hi : Integrable d q := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnon).mpr (hcost'.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon] at hcost'
  have hreal := (ENNReal.ofReal_le_ofReal_iff hr).mp hcost'
  let D := (X × Y) × (X × Y)
  let A : D → ℝ := fun z => φ (c * dist z.1.1 z.2.1)
  let B : D → ℝ := fun z => φ (c * dist z.1.2 z.2.2)
  have hA : Integrable A (q.prod q) := by
    apply Integrable.of_bound (C := ‖φ‖) _ (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
    exact (φ.continuous.comp (continuous_const.mul
      (continuous_fst.fst.dist continuous_snd.fst))).aestronglyMeasurable
  have hB : Integrable B (q.prod q) := by
    apply Integrable.of_bound (C := ‖φ‖) _ (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
    exact (φ.continuous.comp (continuous_const.mul
      (continuous_fst.snd.dist continuous_snd.snd))).aestronglyMeasurable
  let K : ℝ := (L : ℝ) * |c|
  have hK : 0 ≤ K := mul_nonneg L.coe_nonneg (abs_nonneg _)
  have hpoint (z : D) : |A z - B z| ≤ K * (d z.1 + d z.2) := by
    calc
      |A z - B z| ≤ (L : ℝ) * |c * dist z.1.1 z.2.1 - c * dist z.1.2 z.2.2| :=
        hφ.dist_le_mul _ _
      _ = K * |dist z.1.1 z.2.1 - dist z.1.2 z.2.2| := by rw [← mul_sub, abs_mul, ← mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [← he.dist_eq z.1.1 z.2.1, ← he'.dist_eq z.1.2 z.2.2]
        exact distance_distortion _ _ _ _
  rw [probe_eq_integral_of_marginal φ c μ q measurable_fst hq.fst_eq,
    probe_eq_integral_of_marginal φ c ν q measurable_snd hq.snd_eq]
  change |(∫ z, A z ∂q.prod q) - ∫ z, B z ∂q.prod q| ≤ _
  rw [← integral_sub hA hB]
  calc
    _ ≤ ∫ z, |A z - B z| ∂q.prod q := abs_integral_le_integral_abs
    _ ≤ ∫ z, K * (d z.1 + d z.2) ∂q.prod q := integral_mono (hA.sub hB).abs
      (((hi.comp_fst q).add (hi.comp_snd q)).const_mul K) hpoint
    _ = K * ((∫ z, d z ∂q) + ∫ z, d z ∂q) := by
      rw [integral_const_mul, integral_add (hi.comp_fst q) (hi.comp_snd q),
        integral_fun_fst, integral_fun_snd]
      simp
    _ ≤ _ := by dsimp [K] at *; nlinarith [mul_le_mul_of_nonneg_left hreal hK]

open Bamler MetricFlow

/-- The intrinsic scalar observations of two measured flow slices at every
good time in Bamler's actual comparison differ by at most twice the
radius, times the scaled Lipschitz constant. -/
theorem abs_pairDistanceProbe_sub_le_of_admissibleComparison
    {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow (I i)} {A J : Set ℝ}
    {C : Correspondence F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (t : (A \ D.exceptional : Set ℝ))
    (φ : ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ) :
    |pairDistanceProbe φ c (μ.probability (C.leftTime i j (D.commonTime t))) -
      pairDistanceProbe φ c (ν.probability (C.rightTime i j (D.commonTime t)))| ≤
      2 * (L : ℝ) * |c| * r :=
  abs_pairDistanceProbe_sub_le_of_coupling (C.isometry_embedding i ⟨t, (D.defined t.2).1⟩)
    (C.isometry_embedding j ⟨t, (D.defined t.2).2⟩)
    (μ.probability (C.leftTime i j (D.commonTime t)))
    (ν.probability (C.rightTime i j (D.commonTime t)))
    (D.coupling t) (D.isCoupling t) D.positive.le (D.coupling_cost_le t) φ hφ c

end
end BryantBlueprint.SphericalEnd
