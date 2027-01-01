/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleObservation
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
import Mathlib.MeasureTheory.Integral.Prod

/-! # Three-sample stability under actual admissible flow comparisons

Use three independent copies of the one-time comparison coupling. Every
edge distortion is bounded by the sum of its two endpoint errors, hence
the sup norm of all three edge distortions is bounded by their total.
-/
open Set MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section

theorem abs_tripleDistanceProbe_sub_le_of_coupling
    {X : Type*} {Y : Type*} {Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {e : X → Z} {e' : Y → Z} (he : Isometry e) (he' : Isometry e')
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (q : Measure (X × Y))
    (hq : q.IsCoupling μ ν) {r : ℝ} (hr : 0 ≤ r)
    (hcost : (∫⁻ z, edist (e z.1) (e' z.2) ∂q) ≤ ENNReal.ofReal r)
    (φ : Triple ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ) :
    |tripleDistanceProbe φ c μ - tripleDistanceProbe φ c ν| ≤
      3 * (L : ℝ) * |c| * r := by
  let := hq.isProbabilityMeasure
  let d : X × Y → ℝ := fun z => dist (e z.1) (e' z.2)
  have hd (z : X × Y) : 0 ≤ d z := dist_nonneg
  have hcont : Continuous d := (he.continuous.comp continuous_fst).dist
    (he'.continuous.comp continuous_snd)
  have hnon : ∀ᵐ z ∂q, 0 ≤ d z := ae_of_all _ hd
  have hcost' : (∫⁻ z, ENNReal.ofReal (d z) ∂q) ≤ ENNReal.ofReal r := by
    simpa only [edist_dist, d] using hcost
  have hi : Integrable d q := ⟨hcont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnon).mpr (hcost'.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon] at hcost'
  have hreal := (ENNReal.ofReal_le_ofReal_iff hr).mp hcost'
  let T := Triple (X × Y)
  let m := q.prod (q.prod q)
  let xs : T → Triple X := fun z => (z.1.1, z.2.1.1, z.2.2.1)
  let ys : T → Triple Y := fun z => (z.1.2, z.2.1.2, z.2.2.2)
  let A := fun z => φ (tripleDistances c (xs z))
  let B := fun z => φ (tripleDistances c (ys z))
  have hdX : Continuous (tripleDistances (X := X) c) :=
    continuous_tripleDistances.comp (continuous_const.prodMk continuous_id)
  have hdY : Continuous (tripleDistances (X := Y) c) :=
    continuous_tripleDistances.comp (continuous_const.prodMk continuous_id)
  have hA : Integrable A m := Integrable.of_bound
    (φ.continuous.comp (hdX.comp (by dsimp [xs]; fun_prop))).aestronglyMeasurable _
    (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
  have hB : Integrable B m := Integrable.of_bound
    (φ.continuous.comp (hdY.comp (by dsimp [ys]; fun_prop))).aestronglyMeasurable _
    (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
  let K := (L : ℝ) * |c|
  have hK : 0 ≤ K := mul_nonneg L.coe_nonneg (abs_nonneg _)
  let total := fun z : T => d z.1 + (d z.2.1 + d z.2.2)
  have hed (z w : X × Y) : dist (c * dist z.1 w.1) (c * dist z.2 w.2) ≤ |c| * (d z + d w) := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← he.dist_eq z.1 w.1, ← he'.dist_eq z.2 w.2]
    exact mul_le_mul_of_nonneg_left (dist_dist_dist_le ..) (abs_nonneg c)
  have hpoint (z : T) : |A z - B z| ≤ K * total z := by
    apply (hφ.dist_le_mul _ _).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    change max _ (max _ _) ≤ _
    have edge (x y : X × Y) (h : d x + d y ≤ total z) :
        dist (c * dist x.1 y.1) (c * dist x.2 y.2) ≤ |c| * total z :=
      (hed x y).trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    refine max_le (edge z.1 z.2.1 ?_) (max_le (edge z.2.1 z.2.2 ?_) (edge z.1 z.2.2 ?_))
    all_goals dsimp [total]; linarith [hd z.1, hd z.2.1, hd z.2.2]
  have hi₂ : Integrable (fun z : (X × Y) × (X × Y) => d z.1 + d z.2) (q.prod q) :=
    (hi.comp_fst q).add (hi.comp_snd q)
  have ht : Integrable total m := (hi.comp_fst _).add (hi₂.comp_snd q)
  have heval : (∫ z, total z ∂m) = 3 * ∫ z, d z ∂q := by
    change (∫ z, d z.1 + (d z.2.1 + d z.2.2) ∂q.prod (q.prod q)) = _
    rw [integral_add (hi.comp_fst _) (hi₂.comp_snd q), integral_fun_fst d,
      integral_fun_snd (fun z : (X × Y) × (X × Y) => d z.1 + d z.2),
      integral_add (hi.comp_fst q) (hi.comp_snd q),
      integral_fun_fst d, integral_fun_snd d]
    simp; ring
  rw [tripleProbe_eq_integral_of_marginal φ c μ q measurable_fst hq.fst_eq,
    tripleProbe_eq_integral_of_marginal φ c ν q measurable_snd hq.snd_eq]
  change |(∫ z, A z ∂m) - ∫ z, B z ∂m| ≤ _
  rw [← integral_sub hA hB]
  calc
    _ ≤ ∫ z, |A z - B z| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ z, K * total z ∂m := integral_mono (hA.sub hB).abs (ht.const_mul K) hpoint
    _ = K * (3 * ∫ z, d z ∂q) := by rw [integral_const_mul, heval]
    _ ≤ _ := by dsimp [K] at *; nlinarith [mul_le_mul_of_nonneg_left hreal hK]

theorem abs_tripleDistanceProbe_sub_le_of_admissibleComparison
    {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow (I i)} {A J : Set ℝ}
    {C : Correspondence F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (t : (A \ D.exceptional : Set ℝ))
    (φ : Triple ℝ →ᵇ ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) (c : ℝ) :
    |tripleDistanceProbe φ c (μ.probability (C.leftTime i j (D.commonTime t))) -
      tripleDistanceProbe φ c (ν.probability (C.rightTime i j (D.commonTime t)))| ≤
      3 * (L : ℝ) * |c| * r :=
  abs_tripleDistanceProbe_sub_le_of_coupling (C.isometry_embedding i ⟨t, (D.defined t.2).1⟩)
    (C.isometry_embedding j ⟨t, (D.defined t.2).2⟩)
    (μ.probability (C.leftTime i j (D.commonTime t)))
    (ν.probability (C.rightTime i j (D.commonTime t)))
    (D.coupling t) (D.isCoupling t) D.positive.le (D.coupling_cost_le t) φ hφ c

end
end BryantBlueprint.SphericalEnd
