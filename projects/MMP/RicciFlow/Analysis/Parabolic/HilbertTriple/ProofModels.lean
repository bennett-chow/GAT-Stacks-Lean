/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofApproximation

/-! Concrete models: a dense non-surjective inclusion, actual changing-mass and incompatible
initial data, and the zero-dimensional Hilbert space. The boundary orbit is constructed
separately. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Any actual regular curve gives native compatible data and its prescribed trace. -/
theorem regular_curve_trace (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T) (v : timeH1 V T) :
    ∃ w : timeH1 (V →L[ℝ] ℝ) T,
      w.initial = massOnV V W ι v.initial ∧
      Compatible V W ι T v.toFunL2 w ∧
      IsTrace V W ι T v.toFunL2 w (fun t => ι (v.toFun t)) := by
  obtain ⟨w, hwi, hw, hwd⟩ := exists_timeH1_comp_clm (massOnV V W ι) v
  have hrep : v.toFunL2 =ᵐ[timeMeasure T] v.toFun :=
    coeFn_ofContinuousOn v.continuousOn_toFun
  have hcompat : Compatible V W ι T v.toFunL2 w := by
    filter_upwards [hrep, ae_restrict_mem measurableSet_Icc] with t ht htm
    rw [ht, hw t htm]
  have hc : ContinuousOn (fun t => ι (v.toFun t)) (Icc (0 : ℝ) T) :=
    ι.continuous.comp_continuousOn v.continuousOn_toFun
  refine ⟨w, hwi, hcompat, hc, ?_, ?_, ?_, both_strong_traces W T hT _ hc⟩
  · filter_upwards [hrep] with t ht
    rw [ht]
  · intro t ht
    exact (hw t ht).symm
  · intro a b ha hb
    refine ⟨(IntegrableOn.mono_set (dual_pair_integrable V T w.deriv v.toFunL2)
      (uIcc_subset_Icc ha hb)).intervalIntegrable, ?_⟩
    rw [regular_energy V W ι T v a b ha hb]
    apply integral_congr_time_ae (ha := ha) (hb := hb)
    filter_upwards [hrep, hwd] with t ht hdt
    rw [ht, hdt]

namespace Models

/-- The specified initial datum is an actual native square-summable sequence. -/
def boundaryInitial : SeqH := ⟨weight, by
  apply memℓp_gen
  have he (n : ℕ) : ‖weight n‖ ^ (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) ^ n := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, weight, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  simpa only [he] using summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)⟩

/-- Coordinates of the actual initial datum. -/
@[simp] theorem boundaryInitial_apply (n : ℕ) : boundaryInitial n = weight n := rfl

/-- Its full Hilbert norm has the exact geometric-series value 4/3. -/
theorem boundaryInitial_norm_sq : ‖boundaryInitial‖ ^ 2 = 4 / 3 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have he (n : ℕ) : inner ℝ (boundaryInitial n) (boundaryInitial n) = (1 / 4 : ℝ) ^ n := by
    simp only [Real.inner_apply, boundaryInitial_apply, weight]
    rw [← mul_pow]
    norm_num
  simp only [he]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
  norm_num

/-- Every finite-support vector is in the actual diagonal range. -/
theorem diagonal_single (n : ℕ) (a : ℝ) :
    diagonal (lp.single 2 n (a / weight n)) = lp.single 2 n a := by
  apply Subtype.ext
  funext k
  by_cases hk : k = n
  · subst k
    simp only [diagonal_apply, lp.single_apply_self]
    field_simp [show weight n ≠ 0 from pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  · simp only [diagonal_apply, lp.single_apply_ne 2 n _ hk, mul_zero]

/-- Density follows from the original lp finite-support expansion. -/
theorem diagonal_dense : DenseRange diagonal := by
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  filter_upwards [] with s
  apply subset_closure
  refine ⟨∑ n ∈ s, lp.single 2 n (x n / weight n), ?_⟩
  simp only [map_sum, diagonal_single]

/-- The initial datum is genuinely outside the range: its hypothetical preimage is constant one. -/
theorem boundaryInitial_not_in_range : boundaryInitial ∉ Set.range diagonal := by
  rintro ⟨x, hx⟩
  have hxone (n : ℕ) : x n = 1 := by
    have hn := congrArg (fun y : SeqH => y n) hx
    change weight n * x n = weight n at hn
    exact mul_left_cancel₀ (show weight n ≠ 0 from
      pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0))
      (by simpa only [mul_one] using hn)
  have hs := x.property.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsone : Summable (fun _ : ℕ => (1 : ℝ)) := by
    simpa only [hxone, norm_one, Real.one_rpow] using hs
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsone.tendsto_atTop_zero
  norm_num at he

/-- All dense non-surjective model clauses, with the exact prescribed norm. -/
theorem dense_nonsurjective_model : DenseNonsurjectiveContract := by
  refine ⟨diagonal_injective, diagonal_dense, ?_, boundaryInitial,
    boundaryInitial_apply, boundaryInitial_norm_sq, boundaryInitial_not_in_range⟩
  intro hs
  exact boundaryInitial_not_in_range (hs boundaryInitial)

/-- A regular real curve with the actual changing-mass derivative retained. -/
theorem variable_mass_model : VariableMassContract := by
  have hf : ContDiffOn ℝ 1 (fun t : ℝ => 1 + t) (Icc (0 : ℝ) 1) := by fun_prop
  let v := timeH1.ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) (fun t : ℝ => 1 + t) hf
  have hv : EqOn v.toFun (fun t : ℝ => 1 + t) (Icc (0 : ℝ) 1) :=
    timeH1.toFun_ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) (fun t : ℝ => 1 + t) hf
  obtain ⟨w, _, hw, htrace⟩ := regular_curve_trace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1
    (by norm_num) v
  have hrep : v.toFunL2 =ᵐ[timeMeasure 1] (fun t => 1 + t) := by
    filter_upwards [coeFn_ofContinuousOn v.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with t ht htm
    exact ht.trans (hv htm)
  have htrace' : IsTrace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 v.toFunL2 w (fun t => 1 + t) := by
    rcases htrace with ⟨hc, hae, hmass, henergy, _, _⟩
    have hc' : ContinuousOn (fun t : ℝ => 1 + t) (Icc (0 : ℝ) 1) := by fun_prop
    refine ⟨hc', hrep.symm, ?_, ?_, both_strong_traces ℝ 1 (by norm_num) _ hc'⟩
    · intro t ht
      simpa only [ContinuousLinearMap.id_apply, hv ht] using hmass t ht
    · intro a b ha hb
      simpa only [ContinuousLinearMap.id_apply, hv ha, hv hb] using henergy a b ha hb
  refine ⟨v.toFunL2, w, hrep, hw, htrace', variable_mass_derivative, ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp s * (1 + s) ^ 2)
      (Real.exp t * ((1 + t) ^ 2 + 2 * (1 + t))) t := by
    convert variable_mass_derivative t using 1
    ring
  have hi : IntervalIntegrable (fun t => Real.exp t * ((1 + t) ^ 2 + 2 * (1 + t)))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  norm_num at hftc ⊢
  simpa only [mul_comm] using hftc.symm

/-- Constant one has the compatible datum one, and cannot have datum zero. -/
theorem incompatible_datum_model : IncompatibleDatumContract := by
  have hf : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) := contDiffOn_const
  let v := timeH1.ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) (fun _ : ℝ => (1 : ℝ)) hf
  have hv : EqOn v.toFun (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) :=
    timeH1.toFun_ofContDiffOn (by norm_num : (0 : ℝ) ≤ 1) (fun _ : ℝ => (1 : ℝ)) hf
  obtain ⟨w, hwi, hw, htrace⟩ := regular_curve_trace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1
    (by norm_num) v
  have hrep : v.toFunL2 =ᵐ[timeMeasure 1] (fun _ => (1 : ℝ)) := by
    filter_upwards [coeFn_ofContinuousOn v.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with t ht htm
    exact ht.trans (hv htm)
  have htrace' : IsTrace ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 v.toFunL2 w (fun _ => 1) := by
    rcases htrace with ⟨_, _, hmass, henergy, _, _⟩
    refine ⟨continuousOn_const, hrep.symm, ?_, ?_,
      both_strong_traces ℝ 1 (by norm_num) _ continuousOn_const⟩
    · intro t ht
      simpa only [ContinuousLinearMap.id_apply, hv ht] using hmass t ht
    · intro a b ha hb
      simpa only [ContinuousLinearMap.id_apply, hv ha, hv hb] using henergy a b ha hb
  have hi : w.initial = massEmbedding ℝ ℝ (ContinuousLinearMap.id ℝ ℝ) 1 := by
    rw [hwi]
    rfl
  refine ⟨v.toFunL2, w, hw, htrace', hi, ?_⟩
  rw [hi]
  intro he
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  norm_num [massEmbedding_apply] at this

/-- The zero-dimensional native Hilbert model has zero dual and energy values. -/
theorem zero_dimensional_model : ZeroDimensionalContract := by
  refine ⟨?_, (full_trace_producer ZeroH ZeroH).1 (ContinuousLinearMap.id ℝ ZeroH)⟩
  have hzero : ∀ t : ℝ, (0 : timeH1 (ZeroH →L[ℝ] ℝ) 1).toFun t = 0 :=
    fun _ => Subsingleton.elim _ _
  refine ⟨continuousOn_const, ?_, ?_, ?_,
    both_strong_traces ZeroH 1 (by norm_num) _ continuousOn_const⟩
  · exact Eventually.of_forall fun _ => Subsingleton.elim _ _
  · intro t ht
    rw [hzero]
    rfl
  · intro a b ha hb
    have he : (fun t => (0 : timeH1 (ZeroH →L[ℝ] ℝ) 1).deriv t
        ((0 : timeL2 ZeroH 1) t)) = fun _ => (0 : ℝ) := by
      funext t
      rw [Subsingleton.elim ((0 : timeL2 ZeroH 1) t) (0 : ZeroH)]
      exact map_zero _
    constructor
    · rw [he]
      exact intervalIntegrable_const
    · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      have he' : (fun t => 2 * (0 : timeH1 (ZeroH →L[ℝ] ℝ) 1).deriv t
          ((0 : timeL2 ZeroH 1) t)) = fun _ => (0 : ℝ) := by
        funext t
        rw [congrFun he t, mul_zero]
      rw [he', intervalIntegral.integral_zero]

end Models
end Pro.HilbertTriple
