/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceBallInTerminalWindow
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow

/-! # Localization in one terminal-pole window for a bounded region of the tangent soliton -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Distance to the distinguished probability is scaled by the same factor as spatial lengths.
The formula holds even before establishing finiteness of the transport cost. -/
theorem solitonModel_transport_to_distinguished_probability
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI F μ X) (t : I) (x : X) :
    wassersteinOnePrimal (Measure.dirac (S.phiInv t x)).toProbabilityMeasure (μ.probability t) =
      (solitonScale t : ℝ≥0∞) * ∫⁻ y, edist x y ∂(S.potential : Measure X) := by
  rw [wassersteinOnePrimal_dirac, ← S.map_phi_probability t]
  rw [lintegral_map (by fun_prop) (S.measurable_phi t)]
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro y
  rw [edist_dist, S.dist_eq, S.phi_phiInv, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal, edist_dist]

/-- Kernel contraction at the original pole localizes a whole bounded soliton region throughout
the fixed negative slab. The sole measure in model coordinates is the actual distinguished law. -/
theorem solitonModel_terminal_window_on_negative_slab
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) (p : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X) (o : X) (k : ℕ) :
    let tq (t : Iio (0 : ℝ)) : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨t, full.ge (mem_Iic.mpr t.2.le), t.2⟩
    ∃ A : ℝ≥0, ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ closedBall o k,
      (⟨t, S.phiInv (tq t) x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p ⟨-3, by norm_num⟩ A := by
  intro tq
  let top : Q.times := ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩
  let : Subsingleton (Q.flow.Slice top) := pole.2
  let T (t : Iio (0 : ℝ)) : Q.times := ⟨t, full.ge (mem_Iic.mpr t.2.le)⟩
  have htop (t : Iio (0 : ℝ)) : T t ≤ top := by
    change (t : ℝ) ≤ 0
    exact le_of_lt (mem_Iio.mp t.2)
  let z (t : Iio (0 : ℝ)) (x : X) : Q.flow.Slice (T t) := S.phiInv (tq t) x
  have eqKernel (t : Iio (0 : ℝ)) : Q.flow.kernelProbability (T t) top (htop t) p =
      Q.conjugate.probability (T t) := Subtype.ext
    (Q.conjugate.probability_eq_kernel_of_subsingleton top p (T t) (htop t)).symm
  let base : Iio (0 : ℝ) := ⟨-3, by norm_num⟩
  let ref : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  let moment := ∫⁻ y, edist o y ∂(S.potential : Measure X)
  have finite : moment < ⊤ := by
    have cost := solitonModel_transport_to_distinguished_probability S (tq ref) o
    have scale : solitonScale (tq ref) = 1 := by
      change NNReal.sqrt (Real.toNNReal (-(-1 : ℝ))) = 1
      norm_num
    rw [scale, ENNReal.coe_one, one_mul] at cost
    dsimp only [moment]
    rw [← cost]
    change wassersteinOnePrimal (Measure.dirac (z ref o)).toProbabilityMeasure
      (Q.conjugate.probability (T ref)) < ⊤
    rw [← eqKernel, wassersteinOnePrimal_dirac]
    exact (hH.hasFiniteKernelFirstMoments (T ref) top (htop ref) (z ref o) p).lt_top
  obtain ⟨b, hb, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp finite
  refine ⟨2 * (k + b) + 1, ?_⟩
  intro t ht x hx
  have bt : base ≤ t := by change -3 ≤ (t : ℝ); linarith only [ht.1]
  refine ⟨bt, ?_⟩
  change wassersteinOnePrimal (Q.flow.kernelProbability (T base) top (htop base) p)
    (Q.flow.kernelProbability (T base) (T t) bt (z t x)) < _
  have contract := Q.flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
    (T base) (T t) top (T t) bt (htop t) le_rfl p (z t x)
  rw [Q.flow.kernelProbability_self, eqKernel t,
    wassersteinOnePrimal_comm (Q.conjugate.probability (T t))
      (Measure.dirac (z t x)).toProbabilityMeasure] at contract
  have cost : wassersteinOnePrimal (Measure.dirac (z t x)).toProbabilityMeasure
      (Q.conjugate.probability (T t)) =
        (solitonScale (tq t) : ℝ≥0∞) * ∫⁻ y, edist x y ∂(S.potential : Measure X) :=
    solitonModel_transport_to_distinguished_probability S (tq t) x
  have tri : (∫⁻ y, edist x y ∂(S.potential : Measure X)) ≤ (k : ℝ≥0∞) + moment := by
    have d : edist x o ≤ (k : ℝ≥0∞) := by
      rw [edist_dist]
      exact_mod_cast (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hx))
    calc
      _ ≤ ∫⁻ y, (k : ℝ≥0∞) + edist o y ∂(S.potential : Measure X) :=
        lintegral_mono fun y => (edist_triangle x o y).trans (add_le_add_left d _)
      _ = _ := by rw [lintegral_add_left measurable_const]; simp [moment]
  have scale : solitonScale (tq t) ≤ 2 := by
    change NNReal.sqrt (Real.toNNReal (-(t : ℝ))) ≤ 2
    apply NNReal.sqrt_le_iff_le_sq.mpr
    apply Real.toNNReal_le_iff_le_coe.mpr
    norm_num
    linarith only [ht.1]
  have control := cost.le.trans
    (mul_le_mul' (ENNReal.coe_le_coe.mpr scale) (tri.trans (add_le_add le_rfl hb.le)))
  have bound := contract.trans control
  apply bound.trans_lt
  exact ENNReal.coe_lt_coe.mpr (lt_add_one _)

end RicciFlow.VolumeDichotomy
