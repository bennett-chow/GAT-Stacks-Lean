/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.VectorHessianSegments
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The full Euclidean chord error is controlled on one measurable set of
endpoint pairs for all interpolation times. The Hessian energy is the sum
over the actual coordinate tuple, with no target-rank loss. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem pair_tuple_affine_error_majorant
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {k : ℕ} {u : Fin k → M → ℝ}
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U) :
    ∃ C : M × M → ℝ≥0∞,
      AEMeasurable C ((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g)) ∧
      (∀ xy ∈ A ×ˢ B, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (fun j => u j (minJoin g hEnorm xy.1 xy.2 t)) -
          ((1 - t) • WithLp.toLp 2 (fun j => u j xy.1) +
            t • WithLp.toLp 2 (fun j => u j xy.2))‖ₑ ≤ C xy) ∧
      (∫⁻ xy in A ×ˢ B, C xy ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal (4 * r) *
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) *
        (Integral.Measure.riemannianVolumeMeasure I M g A +
          Integral.Measure.riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g y 2 (hessTensorAt g (u j) y)))
          ∂Integral.Measure.riemannianVolumeMeasure I M g := by
  classical
  let μ := Integral.Measure.riemannianVolumeMeasure I M g
  let Hf := fun y => ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g y 2 (hessTensorAt g (u j) y)))
  let G := U.indicator Hf
  have hG : Measurable G := by
    have hc : ContinuousOn Hf U := by
      intro x hx
      exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
        (tendsto_finsetSum _ (fun j _ =>
          continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (hu j) hx))).continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic G hG
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}, G y ∂μ) =
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}, Hf y ∂μ := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact indicator_of_mem (hballU hy) _
  rw [henergy] at hseg
  have hp (xy : M × M) (hxy : xy ∈ A ×ˢ B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖WithLp.toLp 2 (fun j => u j (minJoin g hEnorm xy.1 xy.2 t)) -
          ((1 - t) • WithLp.toLp 2 (fun j => u j xy.1) +
            t • WithLp.toLp 2 (fun j => u j xy.2))‖ₑ ≤
        ENNReal.ofReal (4 * r) * (riemannianEDist I xy.1 xy.2 *
          ∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 s)) := by
    have hpath : MapsTo (minJoin g hEnorm xy.1 xy.2) (Icc (0 : ℝ) 1) U := by
      intro s hs
      exact hballU (minJoin_mem_ball_three_mul g hEnorm o hr (hAsub hxy.1) (hBsub hxy.2) hs)
    have h := enorm_sub_affine_minJoin_tuple_le_hessian g hEnorm hU hu xy.1 xy.2 hpath ht
    have hGeq : (∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 s)) =
        ∫⁻ s in Icc (0 : ℝ) 1, Hf (minJoin g hEnorm xy.1 xy.2 s) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s hs
      exact indicator_of_mem (hpath hs) _
    rw [hGeq]
    have hlen : riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (2 * r) := by
      calc
        _ ≤ riemannianEDist I xy.1 o + riemannianEDist I o xy.2 := riemannianEDist_triangle
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
          add_le_add (by rw [riemannianEDist_comm]; exact (hAsub hxy.1).le) (hBsub hxy.2).le
        _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
    have hdouble : (2 : ℝ≥0∞) * riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (4 * r) := by
      calc
        _ ≤ 2 * ENNReal.ofReal (2 * r) := mul_le_mul' le_rfl hlen
        _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    apply h.trans
    calc
      _ = (2 * riemannianEDist I xy.1 xy.2) * (riemannianEDist I xy.1 xy.2 *
          ∫⁻ s in Icc (0 : ℝ) 1, Hf (minJoin g hEnorm xy.1 xy.2 s)) := by ring
      _ ≤ _ := mul_le_mul' hdouble le_rfl
  refine ⟨fun xy => ENNReal.ofReal (4 * r) * (riemannianEDist I xy.1 xy.2 *
    ∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 s)), ?_, hp, ?_⟩
  · exact (aemeasurable_lintegral_minJoin_Icc g hEnorm G hG 0 1).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul' le_rfl hseg).trans_eq (by simp only [mul_assoc, Hf, μ])

/-- The average chord error at any fixed interpolation time. -/
theorem lintegral_pair_tuple_affine_error_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {k : ℕ} {u : Fin k → M → ℝ}
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫⁻ xy in A ×ˢ B,
      ‖WithLp.toLp 2 (fun j => u j (minJoin g hEnorm xy.1 xy.2 t)) -
          ((1 - t) • WithLp.toLp 2 (fun j => u j xy.1) +
            t • WithLp.toLp 2 (fun j => u j xy.2))‖ₑ
      ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal (4 * r) *
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) *
        (Integral.Measure.riemannianVolumeMeasure I M g A +
          Integral.Measure.riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g y 2 (hessTensorAt g (u j) y)))
          ∂Integral.Measure.riemannianVolumeMeasure I M g := by
  obtain ⟨C, _, hC, hbound⟩ := pair_tuple_affine_error_majorant g hEnorm hn o hq hr
    hA hB hAsub hBsub hU hballU hRic hu
  exact (setLIntegral_mono' (hA.prod hB) (fun xy hxy => hC xy hxy t ht)).trans hbound

/-- One measurable set of endpoint pairs has small affine interpolation
error at every time on the actual minimizing segment. The discarded
product volume is controlled by the Hessian integral and the threshold. -/
theorem exists_measurable_goodPairs_tuple_affine_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {k : ℕ} {u : Fin k → M → ℝ}
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) U)
    (τ : ℝ≥0∞) (hτ : τ ≠ 0) (hτtop : τ ≠ (∞ : ℝ≥0∞)) :
    ∃ P : Set (M × M), MeasurableSet P ∧ P ⊆ A ×ˢ B ∧
      ((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g)) ((A ×ˢ B) \ P) ≤
      (ENNReal.ofReal (4 * r) *
        ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) *
        (Integral.Measure.riemannianVolumeMeasure I M g A +
          Integral.Measure.riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (∑ j, normSq0S g y 2 (hessTensorAt g (u j) y)))
          ∂Integral.Measure.riemannianVolumeMeasure I M g) / τ ∧
      ∀ xy ∈ P, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (fun j => u j (minJoin g hEnorm xy.1 xy.2 t)) -
          ((1 - t) • WithLp.toLp 2 (fun j => u j xy.1) +
            t • WithLp.toLp 2 (fun j => u j xy.2))‖ₑ < τ := by
  classical
  let μ := (Integral.Measure.riemannianVolumeMeasure I M g).prod
    (Integral.Measure.riemannianVolumeMeasure I M g)
  obtain ⟨C, hCm, hC, hbound⟩ := pair_tuple_affine_error_majorant g hEnorm hn o hq hr
    hA hB hAsub hBsub hU hballU hRic hu
  let bad := {xy ∈ A ×ˢ B | τ ≤ C xy}
  let P := (A ×ˢ B) \ toMeasurable μ bad
  have hbad : μ bad ≤ (∫⁻ xy in A ×ˢ B, C xy ∂μ) / τ := by
    have h := meas_ge_le_lintegral_div (hCm.restrict (s := A ×ˢ B)) hτ hτtop
    rw [Measure.restrict_apply' (hA.prod hB)] at h
    change μ ((A ×ˢ B) ∩ {xy | τ ≤ C xy}) ≤ _
    simpa only [μ, inter_comm] using h
  refine ⟨P, (hA.prod hB).diff (measurableSet_toMeasurable μ bad), sdiff_subset, ?_, ?_⟩
  · calc
      _ ≤ μ (toMeasurable μ bad) := measure_mono (by
        intro xy hxy
        by_contra hnot
        exact hxy.2 ⟨hxy.1, hnot⟩)
      _ = μ bad := measure_toMeasurable bad
      _ ≤ _ := hbad.trans (ENNReal.div_le_div_right hbound τ)
  · intro xy hxy t ht
    apply (hC xy hxy.1 t ht).trans_lt
    by_contra hnot
    exact hxy.2 (subset_toMeasurable μ bad ⟨hxy.1, not_lt.mp hnot⟩)

end
end RicciFlow.Geometry.Operator
