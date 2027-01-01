/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.DivisorNormalWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
Coordinate logarithms, uniform regularized masses and the actual regular-domain volume.
-/
noncomputable section
open Set MeasureTheory Filter Manifold ContinuousAlternatingMap
open scoped ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal

namespace DifferentialGeometry.ComplexDifferential.CoordinateLog

/-- A bounded product of genuine complex coordinate discs. -/
def polydisc (n : ℕ) (R : ℝ) : Set (Model (n + 2)) := {x | ∀ i, ‖x i‖ ≤ R}

/-- The literal totalized negative coordinate logarithm, agreeing with logLimit. -/
def rawLog (n : ℕ) (x : Model (n + 2)) : ℝ := -Real.log (‖coordinate n x‖ ^ 2)

private theorem log_sq_le_powers {r : ℝ} (hr : 0 ≤ r) :
    Real.log r ^ 2 ≤ 16 * (r ^ (1 / 2 : ℝ) + r ^ (-(1 / 2) : ℝ)) := by
  have hu := Real.log_le_rpow_div hr (show (0 : ℝ) < 1 / 4 by norm_num)
  have hl := Real.neg_rpow_div_le_log hr (show (0 : ℝ) < 1 / 4 by norm_num)
  have hp := Real.rpow_nonneg hr (1 / 4 : ℝ)
  have hn := Real.rpow_nonneg hr (-(1 / 4) : ℝ)
  have he₁ : (r ^ (1 / 4 : ℝ)) ^ 2 = r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hr]
    norm_num
  have he₂ : (r ^ (-(1 / 4) : ℝ)) ^ 2 = r ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_mul_natCast hr]
    norm_num
  by_cases h : 0 ≤ Real.log r
  · have hsq := sq_le_sq₀ h (by positivity : 0 ≤ r ^ (1 / 4 : ℝ) / (1 / 4)) |>.2 hu
    nlinarith [sq_nonneg (r ^ (-(1 / 4) : ℝ))]
  · have hsq := sq_le_sq₀ (by linarith : 0 ≤ -Real.log r)
      (by positivity : 0 ≤ r ^ (-(1 / 4) : ℝ) / (1 / 4)) |>.2
        (by linarith : -Real.log r ≤ r ^ (-(1 / 4) : ℝ) / (1 / 4))
    nlinarith [sq_nonneg (r ^ (1 / 4 : ℝ))]

private theorem locallyIntegrable_log_sq_real :
    LocallyIntegrable (fun t : ℝ => Real.log |t| ^ 2) volume := by
  have hi : LocallyIntegrable (fun t : ℝ => ‖t‖ ^ (-(1 / 2) : ℝ)) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 / 2)
      (by simp) (by norm_num)
    · exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _), one_mul]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hp : LocallyIntegrable (fun t : ℝ => ‖t‖ ^ (1 / 2 : ℝ)) volume :=
    (continuous_norm.rpow_const (by norm_num)).locallyIntegrable
  rw [locallyIntegrable_iff] at hi hp ⊢
  intro K hK
  apply (((hp K hK).add (hi K hK)).const_mul 16).mono'
  · exact ((Real.measurable_log.comp continuous_abs.measurable).pow_const 2).aestronglyMeasurable
  · filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log |t|))]
    exact log_sq_le_powers (abs_nonneg t)

private theorem integrableOn_box_eval {k : ℕ} (i : Fin k) {f : ℝ → ℝ} {R : ℝ}
    (hf : IntegrableOn f (Icc (-R) R) volume) :
    IntegrableOn (fun x : Fin k → ℝ => f (x i)) (Set.univ.pi fun _ => Icc (-R) R)
      volume := by
  classical
  have h : ∀ j : Fin k, Integrable (fun t : ℝ => if j = i then f t else 1)
      (volume.restrict (Icc (-R) R)) := by
    intro j
    by_cases hj : j = i
    · simpa only [hj, ↓reduceIte, IntegrableOn] using hf
    · simp only [hj, ↓reduceIte]
      exact integrable_const 1
  have hp := Integrable.fintype_prod h
  rw [← Measure.restrict_pi_pi] at hp
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, IntegrableOn, volume_pi] using hp

private def realCoordinates (n : ℕ) : Model (n + 2) ≃ᵐ (Fin (2 * (n + 2)) → ℝ) :=
  (realBasis (n + 1)).repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

private theorem realCoordinates_preserving (n : ℕ) :
    MeasurePreserving (realCoordinates n) volume volume :=
  (PiLp.volume_preserving_ofLp _).comp (realBasis (n + 1)).measurePreserving_repr

private theorem realCoordinates_zero (n : ℕ) (x : Model (n + 2)) :
    realCoordinates n x 0 = (coordinate n x).re := by
  change (realBasis (n + 1)).repr x 0 = (x 0).re
  rw [OrthonormalBasis.repr_apply_apply, realBasis_apply]
  simp [realFrame, basisVector, PiLp.inner_apply, apply_ite]

/-- The actual coordinate divisor is null for the original ambient Euclidean volume. -/
theorem coordinate_zero_null (n : ℕ) :
    (volume : Measure (Model (n + 2))) {x | coordinate n x = 0} = 0 := by
  have ha : ∀ᵐ y : Fin (2 * (n + 2)) → ℝ ∂volume, y 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) 0 0
  have hb := (realCoordinates_preserving n).quasiMeasurePreserving.ae ha
  apply measure_mono_null (show {x | coordinate n x = 0} ⊆
    {x | realCoordinates n x 0 = 0} from fun x hx => by
      change realCoordinates n x 0 = 0
      rw [realCoordinates_zero, hx, Complex.zero_re])
  simpa only [not_not] using ae_iff.mp hb

private theorem integrableOn_log_re_sq {n : ℕ} {K : Set (Model (n + 2))}
    (hK : IsCompact K) :
    IntegrableOn (fun x => Real.log |(coordinate n x).re| ^ 2) K volume := by
  obtain ⟨R, _hR, hR⟩ := hK.isBounded.exists_pos_norm_le
  let Q : Set (Fin (2 * (n + 2)) → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hi := integrableOn_box_eval (R := R) (0 : Fin (2 * (n + 2)))
    (locallyIntegrable_log_sq_real.integrableOn_isCompact isCompact_Icc)
  have ht : IntegrableOn (fun x => Real.log |realCoordinates n x 0| ^ 2)
      ((realCoordinates n) ⁻¹' Q) volume :=
    ((realCoordinates_preserving n).restrict_preimage hQ).integrable_comp_of_integrable hi
  have hs : K ⊆ (realCoordinates n) ⁻¹' Q := by
    intro x hx i _
    have hb : |realCoordinates n x i| ≤ R := by
      change ‖((realBasis (n + 1)).repr x) i‖ ≤ R
      exact (PiLp.norm_apply_le _ _).trans (by simpa using hR x hx)
    exact abs_le.mp hb
  have hm := ht.mono_set hs
  simpa only [Function.comp_def, realCoordinates_zero] using hm

private theorem ae_coordinate_re_ne_zero (n : ℕ) :
    ∀ᵐ x : Model (n + 2) ∂volume, (coordinate n x).re ≠ 0 := by
  have ha : ∀ᵐ y : Fin (2 * (n + 2)) → ℝ ∂volume, y 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) 0 0
  simpa only [realCoordinates_zero] using
    (realCoordinates_preserving n).quasiMeasurePreserving.ae ha

private theorem integrableOn_log_coordinate_sq {n : ℕ} {K : Set (Model (n + 2))}
    (hK : IsCompact K) :
    IntegrableOn (fun x => Real.log (‖coordinate n x‖ ^ 2) ^ 2) K volume := by
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hi := integrableOn_log_re_sq hK
  have hc : IntegrableOn (fun _ : Model (n + 2) => Real.log (R + 1) ^ 2) K volume :=
    integrableOn_const (hs := hK.measure_lt_top.ne)
  apply ((hi.add hc).const_mul 8).mono'
  · exact ((Real.measurable_log.comp
      (((coordinate n).continuous.measurable.norm).pow_const 2)).pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (ae_coordinate_re_ne_zero n)] with x hx hne
    have hre : 0 < |(coordinate n x).re| := abs_pos.mpr hne
    have hz : 0 < ‖coordinate n x‖ := hre.trans_le (Complex.abs_re_le_norm _)
    have hzR : ‖coordinate n x‖ ≤ R := (PiLp.norm_apply_le x 0).trans (hR x hx)
    have hl := Real.log_le_log hre (Complex.abs_re_le_norm (coordinate n x))
    have hu := Real.log_le_log hz (hzR.trans (by linarith : R ≤ R + 1))
    have hab : |Real.log ‖coordinate n x‖| ≤
        |Real.log (|(coordinate n x).re|)| + |Real.log (R + 1)| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (Real.log |(coordinate n x).re|), abs_nonneg (Real.log (R + 1))]
      · linarith [le_abs_self (Real.log (R + 1)), abs_nonneg (Real.log |(coordinate n x).re|)]
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hab
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.log_pow]
    dsimp only [Pi.add_apply]
    norm_num only [Nat.cast_ofNat]
    nlinarith [sq_abs (Real.log ‖coordinate n x‖),
      sq_abs (Real.log |(coordinate n x).re|), sq_abs (Real.log (R + 1)),
      sq_nonneg (|Real.log (|(coordinate n x).re|)| - |Real.log (R + 1)|)]

/-- Exact compatibility with the existing logarithmic potential convention. -/
theorem rawLog_eq_logLimit (n : ℕ) (x : Model (n + 2)) :
    rawLog n x = logLimit (coordinate n) (fun _ => 0) x := by
  simp [rawLog, logLimit, weightedNorm, Complex.normSq_eq_norm_sq]

private theorem log_regularization_bound {q R ε : ℝ} (hq : 0 < q) (hR : q ≤ R)
    (hε : ε ∈ Ioc (0 : ℝ) 1) :
    |-Real.log (q + ε)| ≤ |Real.log q| + |Real.log (R + 1)| := by
  have hl := Real.log_le_log hq (show q ≤ q + ε by linarith [hε.1])
  have hu := Real.log_le_log (show 0 < q + ε by linarith [hε.1])
    (show q + ε ≤ R + 1 by linarith [hε.2])
  rw [abs_neg]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log q), abs_nonneg (Real.log (R + 1))]
  · linarith [le_abs_self (Real.log (R + 1)), abs_nonneg (Real.log q)]

private theorem uniform_log_regularization {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {q : X → ℝ} (hq : Measurable q)
    (h1 : Integrable (fun _ : X => (1 : ℝ)) μ)
    (h2 : Integrable (fun x => Real.log (q x) ^ 2) μ)
    (h0 : ∀ᵐ x ∂μ, 0 < q x) {R : ℝ} (hR : ∀ᵐ x ∂μ, q x ≤ R) :
    Integrable (fun x => -Real.log (q x)) μ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (fun x => -Real.log (q x + ε)) μ ∧
      Integrable (fun x => (-Real.log (q x + ε)) ^ 2) μ ∧
      (∫ x, |-Real.log (q x + ε)| ∂μ) ≤ C ∧
      (∫ x, (-Real.log (q x + ε)) ^ 2 ∂μ) ≤ C) ∧
    Tendsto (fun ε : ℝ => ∫ x, (-Real.log (q x + ε) - -Real.log (q x)) ^ 2 ∂μ)
      (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0) := by
  have hraw : Integrable (fun x => -Real.log (q x)) μ := by
    apply (h1.add h2).mono'
    · exact (Real.measurable_log.comp hq).neg.aestronglyMeasurable
    · filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_neg]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|Real.log (q x)| - 1), sq_abs (Real.log (q x))]
  let H : X → ℝ := fun x => 1 + 2 * Real.log (q x) ^ 2 + 2 * Real.log (R + 1) ^ 2
  have hH : Integrable H μ := by
    simpa [H, Pi.add_def] using
      (h1.add (h2.const_mul 2)).add (h1.const_mul (2 * Real.log (R + 1) ^ 2))
  have hH0 (x : X) : 0 ≤ H x := by dsimp [H]; positivity
  have hrawH (x : X) : (-Real.log (q x)) ^ 2 ≤ H x := by
    dsimp [H]
    nlinarith [sq_nonneg (Real.log (q x)), sq_nonneg (Real.log (R + 1))]
  have hbound (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ x ∂μ, |-Real.log (q x + ε)| ≤ H x ∧ (-Real.log (q x + ε)) ^ 2 ≤ H x := by
    filter_upwards [h0, hR] with x hx hxR
    have hab := log_regularization_bound hx hxR hε
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hab
    have hsum : (-Real.log (q x + ε)) ^ 2 ≤
        2 * Real.log (q x) ^ 2 + 2 * Real.log (R + 1) ^ 2 := by
      nlinarith [sq_abs (-Real.log (q x + ε)), sq_abs (Real.log (q x)),
        sq_abs (Real.log (R + 1)), sq_nonneg (|Real.log (q x)| - |Real.log (R + 1)|)]
    dsimp [H]
    constructor
    · nlinarith [sq_nonneg (|-Real.log (q x + ε)| - 1), sq_abs (-Real.log (q x + ε))]
    · linarith
  have hreg (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
      Integrable (fun x => -Real.log (q x + ε)) μ ∧
      Integrable (fun x => (-Real.log (q x + ε)) ^ 2) μ := by
    constructor
    · exact hH.mono' ((Real.measurable_log.comp (hq.add_const ε)).neg.aestronglyMeasurable)
        ((hbound ε hε).mono fun x hx => by simpa only [Real.norm_eq_abs] using hx.1)
    · exact hH.mono'
        (((Real.measurable_log.comp (hq.add_const ε)).neg.pow_const 2).aestronglyMeasurable)
        ((hbound ε hε).mono fun x hx => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (-Real.log (q x + ε)))] using hx.2)
  have hHi : 0 ≤ ∫ x, H x ∂μ := integral_nonneg_of_ae (Eventually.of_forall hH0)
  refine ⟨hraw, ⟨(∫ x, H x ∂μ) + 1, by linarith, ?_⟩, ?_⟩
  · intro ε hε
    refine ⟨(hreg ε hε).1, (hreg ε hε).2, ?_, ?_⟩
    · exact (integral_mono_ae (hreg ε hε).1.abs hH
        ((hbound ε hε).mono fun _ hx => hx.1)).trans (by linarith)
    · exact (integral_mono_ae (hreg ε hε).2 hH
        ((hbound ε hε).mono fun _ hx => hx.2)).trans (by linarith)
  · have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[Ioc (0 : ℝ) 1] 0)
      (F := fun ε x => (-Real.log (q x + ε) - -Real.log (q x)) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun x => 4 * H x) ?_ ?_ (hH.const_mul 4) ?_
    · simpa using hlim
    · exact Eventually.of_forall fun ε =>
        ((((Real.measurable_log.comp (hq.add_const ε)).neg).sub
          (Real.measurable_log.comp hq).neg).pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hbound ε hε] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hrawH x, sq_nonneg (-Real.log (q x + ε) + -Real.log (q x))]
    · filter_upwards [h0] with x hx
      have ht : Tendsto (fun ε : ℝ => q x + ε) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (q x)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := q x) (f := 𝓝[Ioc (0 : ℝ) 1] 0)).add
            (show Tendsto (fun ε : ℝ => ε) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0) from
              tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlog := ((Real.continuousAt_log hx.ne').tendsto.comp ht).neg
      simpa using (hlog.sub_const (-Real.log (q x))).pow 2

/-- A coordinate polydisc is genuinely compact in the original model topology. -/
theorem isCompact_polydisc (n : ℕ) (R : ℝ) : IsCompact (polydisc n R) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 2) => ℂ)).toHomeomorph
  have h := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R)
  simpa only [e, polydisc, Set.preimage, Set.mem_pi, Set.mem_univ, forall_const,
    Metric.mem_closedBall, dist_zero_right, ContinuousLinearEquiv.coe_toHomeomorph,
    PiLp.coe_continuousLinearEquiv] using h

/-- The literal negative coordinate logarithm is locally square integrable, including
compact sets that cross the divisor. -/
theorem integrableOn_rawLog_sq {n : ℕ} {K : Set (Model (n + 2))} (hK : IsCompact K) :
    IntegrableOn (fun x => rawLog n x ^ 2) K volume := by
  simpa only [rawLog, neg_sq] using integrableOn_log_coordinate_sq hK

/-- Uniform regularization on any ambient compact set, with the original volume and
an actual squared-error limit for the complete epsilon filter. -/
theorem regularization_on_compact {n : ℕ} {K : Set (Model (n + 2))} (hK : IsCompact K) :
    IntegrableOn (rawLog n) K volume ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      IntegrableOn (logPotential (coordinate n) (fun _ => 0) ε) K volume ∧
      IntegrableOn (fun x => logPotential (coordinate n) (fun _ => 0) ε x ^ 2) K volume ∧
      (∫ x in K, |logPotential (coordinate n) (fun _ => 0) ε x|) ≤ C ∧
      (∫ x in K, logPotential (coordinate n) (fun _ => 0) ε x ^ 2) ≤ C) ∧
    Tendsto (fun ε : ℝ => ∫ x in K,
      (logPotential (coordinate n) (fun _ => 0) ε x - rawLog n x) ^ 2)
      (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0) := by
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hq : Measurable (fun x => ‖coordinate n x‖ ^ 2) :=
    (coordinate n).continuous.measurable.norm.pow_const 2
  have h1 : Integrable (fun _ : Model (n + 2) => (1 : ℝ)) (volume.restrict K) :=
    integrableOn_const (hs := hK.measure_lt_top.ne)
  have h0 : ∀ᵐ x : Model (n + 2) ∂volume.restrict K, 0 < ‖coordinate n x‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (ae_coordinate_re_ne_zero n)] with x hx
    have hn : coordinate n x ≠ 0 := fun h => hx (by rw [h]; rfl)
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hb : ∀ᵐ x : Model (n + 2) ∂volume.restrict K, ‖coordinate n x‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (sq_le_sq₀ (norm_nonneg _) hRpos.le).2 ((PiLp.norm_apply_le x 0).trans (hR x hx))
  have h := uniform_log_regularization (volume.restrict K) hq h1
    (integrableOn_log_coordinate_sq hK) h0 hb
  unfold rawLog logPotential weightedNorm
  simpa only [IntegrableOn, neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq] using h

private theorem contDiffOn_wedge {d k l : ℕ} {Ω : Set (Model d)}
    {a : Model d → RealForm d k} {b : Model d → RealForm d l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedEnergy {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} {χ : Model (n + 1) → ℝ}
    (hT : ContDiffOn ℝ ∞ T Ω) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (weightedEnergy T χ) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn
        (hχ.fderiv_right (m := ∞) (by simp)).contDiffOn
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn
      (hχ.fderiv_right (m := ∞) (by simp)).contDiffOn

private theorem energy_zero_off_support {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (χ : Model (n + 1) → ℝ)
    {x : Model (n + 1)} (hx : x ∉ tsupport χ) : weightedEnergy T χ x = 0 := by
  rw [weightedEnergy, fderiv_of_notMem_tsupport ℝ hx]
  simpa only [zero_smul, zero_mul] using weightedPair_smul_left (T x) 0 0 0

private theorem mass_integrable {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)} (hT : ContDiffOn ℝ ∞ T Ω)
    {f : Model (n + 1) → ℂ} {χ : Model (n + 1) → ℝ}
    (hf : ContDiffOn ℂ ∞ f Ω) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    Integrable (ClosedForm.positiveMass T χ f (fun _ => 0) ε) volume ∧
    Integrable (ClosedForm.cutoffMass T χ f (fun _ => 0) ε) volume := by
  have hℓ := (contDiffOn_logPotential (ψ := fun _ => 0) hf contDiffOn_const hε).continuousOn
  have hP := (contDiffOn_weightedTrace hT
    (contDiffOn_regularizedCurvature (ψ := fun _ => 0) hΩ hf contDiffOn_const hε)).continuousOn
  have hE := (contDiffOn_weightedEnergy hT hχ).continuousOn
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support (ClosedForm.positiveMass T χ f (fun _ => 0) ε) ⊆
        tsupport χ from ?_)).mp
    · exact (((hχ.continuous.continuousOn.pow 2).mul hℓ.abs).mul hP).mono hs
        |>.integrableOn_compact hc
    · intro x hx
      by_contra hn
      exact hx (by simp [ClosedForm.positiveMass, image_eq_zero_of_notMem_tsupport hn])
  · apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support (ClosedForm.cutoffMass T χ f (fun _ => 0) ε) ⊆ tsupport χ from ?_)).mp
    · exact ((hℓ.pow 2).mul hE).mono hs |>.integrableOn_compact hc
    · intro x hx
      by_contra hn
      exact hx (by simp [ClosedForm.cutoffMass, energy_zero_off_support T χ hn])

/-- The tangential rank loss produces both actual uniform logarithmic mass constants.
No desired integral bound is an assumption. -/
theorem uniform_masses {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (hr : ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * R), coordinate n x = 0 →
      (RankMass.complexGram (tangentBilinear (B x))).rank ≤ n)
    {χ : Model (n + 2) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Metric.closedBall (0 : Model (n + 2)) R) :
    ∃ C1 C3 : ℝ, 0 ≤ C1 ∧ 0 ≤ C3 ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε) volume ∧
      Integrable (ClosedForm.cutoffMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε) volume ∧
      (∫ x, ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x) ≤ C1 ∧
      (∫ x, ClosedForm.cutoffMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x) ≤ C3 ∧
      (∀ x, ClosedForm.curvatureMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x = 0) := by
  let K := Metric.closedBall (0 : Model (n + 2)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Metric.ball (0 : Model (n + 2)) (2 * R) := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  have hT := contDiffOn_fieldWeight hB.1
  obtain ⟨A, hA, hnormal⟩ := normalWeight_domination hR hB hr
  obtain ⟨C, hC, hreg⟩ := (regularization_on_compact hK).2.1
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_weightedEnergy hT hχ).continuousOn.mono hKΩ)
  let E' := max E 0
  have hE' : 0 ≤ E' := le_max_right _ _
  refine ⟨2 * A * D ^ 2 * C, E' * C, by positivity, mul_nonneg hE' hC.le, ?_⟩
  intro ε hε
  have hi := mass_integrable Metric.isOpen_ball hT
    (coordinate n).contDiff.contDiffOn
    hχ hc (hs.trans hKΩ) hε.1
  refine ⟨hi.1, hi.2, ?_, ?_, ?_⟩
  · have heq :
        (∫ x in K, ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x) =
        ∫ x, ClosedForm.positiveMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hn : x ∉ tsupport χ := fun hm => hx (hs hm)
      simp [ClosedForm.positiveMass, image_eq_zero_of_notMem_tsupport hn]
    rw [← heq]
    calc
      _ ≤ ∫ x in K, (2 * A * D ^ 2) * |logPotential (coordinate n) (fun _ => 0) ε x| := by
        apply integral_mono_ae hi.1.integrableOn ((hreg ε hε).1.abs.const_mul _)
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hd : χ x ^ 2 ≤ D ^ 2 := by
          have hd₀ : |χ x| ≤ D := hD x
          have hd₁ := (sq_le_sq₀ (abs_nonneg (χ x)) ((abs_nonneg _).trans hd₀)).2 hd₀
          simpa only [sq_abs] using hd₁
        exact ((hnormal x hx).2.2 ε hε χ).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (abs_nonneg _))
      _ = (2 * A * D ^ 2) * ∫ x in K, |logPotential (coordinate n) (fun _ => 0) ε x| :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hreg ε hε).2.2.1 (by positivity)
  · have heq : (∫ x in K, ClosedForm.cutoffMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x) =
        ∫ x, ClosedForm.cutoffMass (fieldWeight B) χ (coordinate n) (fun _ => 0) ε x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hn : x ∉ tsupport χ := fun hm => hx (hs hm)
      simp [ClosedForm.cutoffMass, energy_zero_off_support (fieldWeight B) χ hn]
    rw [← heq]
    calc
      _ ≤ ∫ x in K, E' * logPotential (coordinate n) (fun _ => 0) ε x ^ 2 := by
        apply integral_mono_ae hi.2.integrableOn ((hreg ε hε).2.1.const_mul E')
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hb : weightedEnergy (fieldWeight B) χ x ≤ E' :=
          (le_abs_self _).trans ((hE x hx).trans (le_max_left _ _))
        dsimp only [ClosedForm.cutoffMass]
        have hm := mul_le_mul_of_nonneg_left hb
          (sq_nonneg (logPotential (coordinate n) (fun _ => 0) ε x))
        nlinarith
      _ = E' * ∫ x in K, logPotential (coordinate n) (fun _ => 0) ε x ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hreg ε hε).2.2.2 hE'
  · intro x
    have hz : weightedTrace (fieldWeight B x) 0 = 0 := by
      simpa only [zero_smul, zero_mul] using weightedTrace_smul (fieldWeight B x) 0 0
    simp [ClosedForm.curvatureMass, hz]

private theorem density_continuousOn_ambient {n : ℕ}
    {Ω U : TopologicalSpace.Opens (Model (n + 1))} {B : Semipositive.Field n}
    {g : LocalMetric n U} (hB : ContDiffOn ℝ ∞ B Ω)
    (he : ∀ x v w : Model (n + 1), g.inner x v w = B x v w) :
    ContinuousOn (density g) (Ω : Set (Model (n + 1))) := by
  have hm : ContinuousOn (fun x => (fun i j : Fin (2 * (n + 1)) =>
      B x (realFrame n _ rfl i) (realFrame n _ rfl j))) (Ω : Set (Model (n + 1))) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hB.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  unfold density
  simp_rw [he]
  rw [continuousOn_iff_continuous_domRestrict] at hm ⊢
  exact hm.matrix_det.sqrt

private theorem physical_restrict_integrable {n : ℕ}
    {Ω U : TopologicalSpace.Opens (Model (n + 1))} {B : Semipositive.Field n}
    {g : LocalMetric n U} (hB : ContDiffOn ℝ ∞ B Ω) (hg : Hermitian g)
    (he : ∀ x v w : Model (n + 1), g.inner x v w = B x v w)
    {K : Set (Model (n + 1))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : Model (n + 1) → ℝ} (hf : IntegrableOn f K volume) :
    Integrable (fun x : U => f x)
      ((physicalMeasure g).restrict {x : U | (x : Model (n + 1)) ∈ K}) := by
  classical
  have hd := (density_continuousOn_ambient hB he).mono hKΩ
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hd
  have hw : IntegrableOn (fun x => density g x * f x) K volume :=
    hf.bdd_mul (hd.aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => hD x hx)
  let F : Model (n + 1) → ℝ := K.indicator (fun x => density g x * f x)
  let A : Set U := {x | (x : Model (n + 1)) ∈ K}
  let H : U → ℝ := A.indicator (fun x => f x)
  have hA : MeasurableSet A := hK.measurableSet.preimage measurable_subtype_coe
  have hF : Integrable F volume := hw.integrable_indicator hK.measurableSet
  have hidentity (x : U) : F x = 1 * density g x * H x := by
    by_cases hx : (x : Model (n + 1)) ∈ K
    · simp [F, H, A, hx]
    · simp [F, H, A, hx]
  have hH := (physical_integral_of_weighted hg F H 1 one_ne_zero hidentity
    hF.integrableOn).1
  exact (integrable_indicator_iff hA).mp hH

/-- The same ambient field produces its native regular metric and the logarithmic L²
statements for the actual physical volume, without a rank assumption or a lower metric bound. -/
theorem physical_regularization {n : ℕ} {R : ℝ} (hR : 0 < R)
    {B : Semipositive.Field (n + 1)}
    (hB : SemipositiveGeometry ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ B)
    (hf : ContDiffOn ℂ ∞ (coordinate n) (Metric.ball 0 (2 * R)))
    (hp : ∀ x ∈ (regularDomain ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      (coordinate n) hf : Set (Model (n + 2))),
      ∀ v : Model (n + 2), v ≠ 0 → 0 < B x v v) :
    ∃ g : LocalMetric (n + 1) (regularDomain ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
        (coordinate n) hf),
      (∀ x v w : Model (n + 2), g.inner x v w = B x v w) ∧ Hermitian g ∧
      let U := regularDomain ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ (coordinate n) hf
      let μ := (physicalMeasure g).restrict
        {x : U | (x : Model (n + 2)) ∈ Metric.closedBall 0 R}
      Integrable (fun x : U => rawLog n x) μ ∧
      Integrable (fun x : U => rawLog n x ^ 2) μ ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
        Integrable (fun x : U => logPotential (coordinate n) (fun _ => 0) ε x) μ ∧
        Integrable (fun x : U => logPotential (coordinate n) (fun _ => 0) ε x ^ 2) μ ∧
        (∫ x : U, |logPotential (coordinate n) (fun _ => 0) ε x| ∂μ) ≤ C ∧
        (∫ x : U, logPotential (coordinate n) (fun _ => 0) ε x ^ 2 ∂μ) ≤ C) ∧
      Tendsto (fun ε : ℝ => ∫ x : U,
        (logPotential (coordinate n) (fun _ => 0) ε x - rawLog n x) ^ 2 ∂μ)
        (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0) := by
  let Ω : TopologicalSpace.Opens (Model (n + 2)) :=
    ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  let U := regularDomain Ω (coordinate n) hf
  obtain ⟨g, he, hg, _hw⟩ := exists_regularMetric hB (coordinate n) hf hp
  let K := Metric.closedBall (0 : Model (n + 2)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Ω := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith))
  let A : Set U := {x | (x : Model (n + 2)) ∈ K}
  let μ := (physicalMeasure g).restrict A
  have hA : MeasurableSet A := hK.measurableSet.preimage measurable_subtype_coe
  have h1 : Integrable (fun _ : U => (1 : ℝ)) μ :=
    physical_restrict_integrable hB.1 hg he hK hKΩ
      (integrableOn_const (hs := hK.measure_lt_top.ne))
  have h2 : Integrable (fun x : U => Real.log (‖coordinate n x‖ ^ 2) ^ 2) μ :=
    physical_restrict_integrable hB.1 hg he hK hKΩ (integrableOn_log_coordinate_sq hK)
  have hq : Measurable (fun x : U => ‖coordinate n x‖ ^ 2) :=
    (((coordinate n).continuous.comp continuous_subtype_val).measurable.norm).pow_const 2
  have h0 : ∀ᵐ x : U ∂μ, 0 < ‖coordinate n x‖ ^ 2 := by
    apply Eventually.of_forall
    intro x
    exact sq_pos_of_pos (norm_pos_iff.mpr x.property.2)
  have hb : ∀ᵐ x : U ∂μ, ‖coordinate n x‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [ae_restrict_mem hA] with x hx
    have hxR : ‖(x : Model (n + 2))‖ ≤ R := by simpa [A, K] using hx
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).2 ((PiLp.norm_apply_le _ 0).trans hxR)
  have hh := uniform_log_regularization μ hq h1 h2 h0 hb
  refine ⟨g, he, hg, ?_⟩
  have hsquare : Integrable (fun x : U => (-Real.log (‖coordinate n x‖ ^ 2)) ^ 2) μ := by
    simpa only [neg_sq] using h2
  have hall := And.intro hh.1 (And.intro hsquare hh.2)
  unfold rawLog logPotential weightedNorm
  simpa only [IntegrableOn, neg_zero, Real.exp_zero, one_mul, Complex.normSq_eq_norm_sq]
    using hall

end DifferentialGeometry.ComplexDifferential.CoordinateLog
