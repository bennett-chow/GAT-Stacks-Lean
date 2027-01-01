/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.CenteredPrimitive
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # One Gaussian primitive operator on an actual augmented L2 space

The independent mean is carried by a unit atom, beside the variance-two Gaussian.
The resulting measure has mass two. Smooth compact data define a dense complex
test module; its actual primitive extends to one L2 operator. The L1 bound holds
for that same operator on every L2 input. No interpolation theorem is asserted.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ContDiff

namespace RicciFlow.Analysis.Gaussian

/-- The Gaussian input and an independent mean atom, without probability rescaling. -/
def gaussianMeanMeasure : Measure (ℝ ⊕ Unit) :=
  (gaussianReal 0 2).map Sum.inl + Measure.dirac (Sum.inr ())

instance : IsFiniteMeasure gaussianMeanMeasure := by
  unfold gaussianMeanMeasure
  infer_instance

/-- The atom has mass one, so the augmented domain has mass two. -/
theorem gaussianMeanMeasure_univ : gaussianMeanMeasure univ = 2 := by
  norm_num [gaussianMeanMeasure, Measure.map_apply measurable_inl MeasurableSet.univ]

/-- A function and its freely specified mean, on the actual disjoint union. -/
def gaussianMeanData (v : ℝ → ℂ) (m : ℂ) : ℝ ⊕ Unit → ℂ :=
  Sum.elim v (fun _ => m)

private instance : MeasurableSingletonClass (ℝ ⊕ Unit) := by
  constructor
  intro a
  cases a with
  | inl x => simpa only [image_singleton] using (measurableSet_singleton x).inl_image
  | inr u => simpa only [image_singleton] using (measurableSet_singleton u).inr_image

private theorem inl_measurableEmbedding : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ Unit) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

private theorem integral_meanMeasure {f : ℝ ⊕ Unit → ℝ}
    (hf : Integrable f gaussianMeanMeasure) :
    (∫ a, f a ∂gaussianMeanMeasure) =
      (∫ x, f (Sum.inl x) ∂gaussianReal 0 2) + f (Sum.inr ()) := by
  rw [gaussianMeanMeasure] at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    inl_measurableEmbedding.integral_map, integral_dirac]

/-- Square-integrability of the augmented data follows from the real-line input. -/
theorem gaussianMeanData_memLp {v : ℝ → ℂ}
    (hv : MemLp v 2 (gaussianReal 0 2)) (m : ℂ) :
    MemLp (gaussianMeanData v m) 2 gaussianMeanMeasure := by
  have hm : AEStronglyMeasurable (gaussianMeanData v m)
      ((gaussianReal 0 2).map Sum.inl) :=
    inl_measurableEmbedding.aestronglyMeasurable_map_iff.mpr hv.aestronglyMeasurable
  have ha : AEStronglyMeasurable (gaussianMeanData v m) gaussianMeanMeasure :=
    hm.add_measure aestronglyMeasurable_dirac
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  rw [gaussianMeanMeasure, integrable_add_measure]
  refine ⟨inl_measurableEmbedding.integrable_map_iff.mpr ?_, integrable_dirac (by finiteness)⟩
  exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv

private theorem norm_lp2_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  change lpNorm f 2 μ ^ 2 = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem norm_toLp_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [norm_lp2_sq]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp fun z : ℂ => ‖z‖ ^ 2)

/-- The actual L2 norm on the augmented measure retains the mean with coefficient one. -/
theorem norm_gaussianMeanData_toLp_sq {v : ℝ → ℂ}
    (hv : MemLp v 2 (gaussianReal 0 2)) (m : ℂ) :
    ‖(gaussianMeanData_memLp hv m).toLp (gaussianMeanData v m)‖ ^ 2 =
      ‖hv.toLp v‖ ^ 2 + ‖m‖ ^ 2 := by
  rw [norm_toLp_sq, integral_meanMeasure
    ((memLp_two_iff_integrable_sq_norm
      (gaussianMeanData_memLp hv m).aestronglyMeasurable).mp
        (gaussianMeanData_memLp hv m)), norm_toLp_sq]
  rfl

private theorem norm_data_sub_same_mean {v w : ℝ → ℂ}
    (hv : MemLp v 2 (gaussianReal 0 2)) (hw : MemLp w 2 (gaussianReal 0 2)) (m : ℂ) :
    ‖(gaussianMeanData_memLp hv m).toLp (gaussianMeanData v m) -
        (gaussianMeanData_memLp hw m).toLp (gaussianMeanData w m)‖ =
      ‖hv.toLp v - hw.toLp w‖ := by
  have he : (gaussianMeanData_memLp hv m).toLp (gaussianMeanData v m) -
      (gaussianMeanData_memLp hw m).toLp (gaussianMeanData w m) =
        (gaussianMeanData_memLp (hv.sub hw) 0).toLp (gaussianMeanData (v - w) 0) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub
      ((gaussianMeanData_memLp hv m).toLp (gaussianMeanData v m))
      ((gaussianMeanData_memLp hw m).toLp (gaussianMeanData w m)),
      (gaussianMeanData_memLp hv m).coeFn_toLp,
      (gaussianMeanData_memLp hw m).coeFn_toLp,
      (gaussianMeanData_memLp (hv.sub hw) 0).coeFn_toLp] with a ha hb hc hd
    simp only [ha, Pi.sub_apply, hb, hc, hd]
    cases a <;> simp [gaussianMeanData]
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_gaussianMeanData_toLp_sq (hv.sub hw) 0, MemLp.toLp_sub hv hw]
  simp

private def compactC1 : Submodule ℂ (ℝ → ℂ) where
  carrier := {v | ContDiff ℝ 1 v ∧ HasCompactSupport v}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hv hw := ⟨hv.1.add hw.1, hv.2.add hw.2⟩
  smul_mem' c _ hv := ⟨hv.1.const_smul c, hv.2.smul_left⟩

private abbrev TestData := compactC1 × ℂ

private theorem test_memLp (d : TestData) : MemLp (d.1 : ℝ → ℂ) 2 (gaussianReal 0 2) :=
  d.1.property.1.continuous.memLp_of_hasCompactSupport d.1.property.2

private def testEmbedding : TestData →ₗ[ℂ] Lp ℂ 2 gaussianMeanMeasure where
  toFun d := (gaussianMeanData_memLp (test_memLp d) d.2).toLp
    (gaussianMeanData d.1 d.2)
  map_add' d e := by
    apply Lp.ext
    filter_upwards [(gaussianMeanData_memLp (test_memLp (d + e)) (d + e).2).coeFn_toLp,
      Lp.coeFn_add
        ((gaussianMeanData_memLp (test_memLp d) d.2).toLp (gaussianMeanData d.1 d.2))
        ((gaussianMeanData_memLp (test_memLp e) e.2).toLp (gaussianMeanData e.1 e.2)),
      (gaussianMeanData_memLp (test_memLp d) d.2).coeFn_toLp,
      (gaussianMeanData_memLp (test_memLp e) e.2).coeFn_toLp] with a ha hb hc hd
    simp only [ha, hb, Pi.add_apply, hc, hd]
    cases a <;> rfl
  map_smul' c d := by
    apply Lp.ext
    filter_upwards [(gaussianMeanData_memLp (test_memLp (c • d)) (c • d).2).coeFn_toLp,
      Lp.coeFn_smul c
        ((gaussianMeanData_memLp (test_memLp d) d.2).toLp (gaussianMeanData d.1 d.2)),
      (gaussianMeanData_memLp (test_memLp d) d.2).coeFn_toLp] with a ha hb hc
    simp only [RingHom.id_apply, ha, hb, Pi.smul_apply, hc]
    cases a <;> rfl

private theorem dense_testEmbedding : DenseRange testEmbedding := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hf : MemLp (fun x : ℝ => f (Sum.inl x)) 2 (gaussianReal 0 2) :=
    (Lp.memLp f).left_of_add_measure.comp_of_map measurable_inl.aemeasurable
  obtain ⟨v, hs, hv, hclose⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (half_pos hε)
  let d : TestData := ⟨⟨v, hv.of_le (by simp), hs⟩, f (Sum.inr ())⟩
  have he : (gaussianMeanData_memLp hf (f (Sum.inr ()))).toLp
      (gaussianMeanData (fun x => f (Sum.inl x)) (f (Sum.inr ()))) = f := by
    apply Lp.ext
    filter_upwards [(gaussianMeanData_memLp hf (f (Sum.inr ()))).coeFn_toLp] with a ha
    rw [ha]
    cases a with
    | inl x => rfl
    | inr u => cases u; rfl
  have hn : dist f (testEmbedding d) =
      ‖hf.toLp (fun x => f (Sum.inl x)) - (test_memLp d).toLp v‖ := by
    rw [dist_eq_norm]
    calc
      _ = ‖(gaussianMeanData_memLp hf (f (Sum.inr ()))).toLp
          (gaussianMeanData (fun x => f (Sum.inl x)) (f (Sum.inr ()))) -
          testEmbedding d‖ := congrArg (fun z => ‖z - testEmbedding d‖) he.symm
      _ = _ := norm_data_sub_same_mean hf (test_memLp d) (f (Sum.inr ()))
  refine ⟨d, ?_⟩
  rw [hn, ← MemLp.toLp_sub hf (test_memLp d), Lp.norm_toLp]
  have he' : eLpNorm ((fun x => f (Sum.inl x)) - v) 2 (gaussianReal 0 2) ≠ (⊤ : ℝ≥0∞) :=
    (hf.sub (test_memLp d)).eLpNorm_ne_top
  have hle : (eLpNorm ((fun x => f (Sum.inl x)) - v) 2 (gaussianReal 0 2)).toReal ≤ ε / 2 :=
    (ENNReal.toReal_le_toReal he' (by simp)).mpr hclose |>.trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  exact hle.trans_lt (half_lt_self hε)

private theorem output_memLp (d : TestData) :
    MemLp (fun x => gaussianCenteredPrimitive d.1 x + d.2) 2 (gaussianReal 0 2) := by
  have hc : Continuous (fun x => gaussianCenteredPrimitive d.1 x + d.2) :=
    (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_gaussianCenteredPrimitive d.1.property.1.continuous x).continuousAt).add
        continuous_const
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (gaussianCenteredPrimitive_integral_norm_sq_add_le d.1.property.1 d.1.property.2 d.2).1

private def testOperator : TestData →ₗ[ℂ] Lp ℂ 2 (gaussianReal 0 2) where
  toFun d := (output_memLp d).toLp (fun x => gaussianCenteredPrimitive d.1 x + d.2)
  map_add' d e := by
    apply Lp.ext
    filter_upwards [(output_memLp (d + e)).coeFn_toLp,
      Lp.coeFn_add
        ((output_memLp d).toLp (fun x => gaussianCenteredPrimitive d.1 x + d.2))
        ((output_memLp e).toLp (fun x => gaussianCenteredPrimitive e.1 x + e.2)),
      (output_memLp d).coeFn_toLp, (output_memLp e).coeFn_toLp] with x ha hb hc hd
    simp only [ha, hb, Pi.add_apply, hc, hd]
    change gaussianCenteredPrimitive ((d.1 : ℝ → ℂ) + e.1) x + (d.2 + e.2) = _
    rw [gaussianCenteredPrimitive_add d.1.property.1.continuous d.1.property.2
      e.1.property.1.continuous e.1.property.2]
    abel
  map_smul' c d := by
    apply Lp.ext
    filter_upwards [(output_memLp (c • d)).coeFn_toLp,
      Lp.coeFn_smul c
        ((output_memLp d).toLp (fun x => gaussianCenteredPrimitive d.1 x + d.2)),
      (output_memLp d).coeFn_toLp] with x ha hb hc
    simp only [RingHom.id_apply, ha, hb, Pi.smul_apply, hc]
    change gaussianCenteredPrimitive (c • (d.1 : ℝ → ℂ)) x + c • d.2 = _
    rw [gaussianCenteredPrimitive_smul, smul_add]

private theorem testOperator_bound (d : TestData) :
    ‖testOperator d‖ ≤ Real.sqrt 2 * ‖testEmbedding d‖ := by
  have he := (gaussianCenteredPrimitive_integral_norm_sq_add_le
    d.1.property.1 d.1.property.2 d.2).2.2
  have hout : ‖testOperator d‖ ^ 2 =
      ∫ x, ‖gaussianCenteredPrimitive d.1 x + d.2‖ ^ 2 ∂gaussianReal 0 2 :=
    norm_toLp_sq (output_memLp d)
  have hin : ‖testEmbedding d‖ ^ 2 =
      (∫ x, ‖(d.1 : ℝ → ℂ) x‖ ^ 2 ∂gaussianReal 0 2) + ‖d.2‖ ^ 2 := by
    rw [show testEmbedding d = (gaussianMeanData_memLp (test_memLp d) d.2).toLp
      (gaussianMeanData d.1 d.2) from rfl, norm_gaussianMeanData_toLp_sq (test_memLp d) d.2,
      norm_toLp_sq (test_memLp d)]
  have hsq : (Real.sqrt 2 * ‖testEmbedding d‖) ^ 2 = 2 * ‖testEmbedding d‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg (testOperator d), mul_nonneg (Real.sqrt_nonneg 2)
    (norm_nonneg (testEmbedding d)), sq_nonneg ‖d.2‖]

/-- The unique continuous L2 extension of the common complex primitive test operator. -/
def gaussianPrimitiveL2 : Lp ℂ 2 gaussianMeanMeasure →L[ℂ] Lp ℂ 2 (gaussianReal 0 2) :=
  testOperator.extendOfNorm testEmbedding

/-- The extension agrees with the literal centered primitive and the specified mean. -/
theorem gaussianPrimitiveL2_apply {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport v) (m : ℂ) :
    gaussianPrimitiveL2 ((gaussianMeanData_memLp
      (hv.continuous.memLp_of_hasCompactSupport hs) m).toLp (gaussianMeanData v m))
      =ᵐ[gaussianReal 0 2] fun x => gaussianCenteredPrimitive v x + m := by
  let d : TestData := ⟨⟨v, hv, hs⟩, m⟩
  have he : gaussianPrimitiveL2 (testEmbedding d) = testOperator d :=
    LinearMap.extendOfNorm_eq dense_testEmbedding ⟨Real.sqrt 2, testOperator_bound⟩ d
  change gaussianPrimitiveL2 (testEmbedding d) =ᵐ[gaussianReal 0 2] _
  rw [he]
  exact (output_memLp d).coeFn_toLp

/-- The exact L2 operator bound; the atom has not been rescaled. -/
theorem norm_gaussianPrimitiveL2_le : ‖gaussianPrimitiveL2‖ ≤ Real.sqrt 2 :=
  LinearMap.opNorm_extendOfNorm_le dense_testEmbedding (Real.sqrt_nonneg 2) testOperator_bound

private def l2ToL1 {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).mono_exponent (p := 1) (by norm_num)).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f)
            (((Lp.memLp g).mono_exponent (p := 1) (by norm_num)).toLp g),
          ((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).coeFn_toLp,
          ((Lp.memLp g).mono_exponent (p := 1) (by norm_num)).coeFn_toLp] with x ha hb hc hd he
        simp only [ha, hb, hc, Pi.add_apply, hd, he]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).mono_exponent (p := 1) (by norm_num)).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f),
          ((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).coeFn_toLp] with x ha hb hc hd
        simp only [RingHom.id_apply, ha, hb, hc, Pi.smul_apply, hd] }
    (μ univ ^ (1 / 2 : ℝ)).toReal (by
      intro f
      change ‖((Lp.memLp f).mono_exponent (p := 1) (by norm_num)).toLp f‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
      have ht : eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) := by finiteness
      have he := ENNReal.toReal_mono ht (by norm_num at h ⊢; exact h)
      simpa only [ENNReal.toReal_mul, mul_comm] using he)

private theorem norm_l2ToL1 {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) : ‖l2ToL1 μ f‖ = lpNorm f 1 μ := by
  exact Lp.norm_toLp f ((Lp.memLp f).mono_exponent (p := 1) (by norm_num))

private theorem testOperator_l1_bound (d : TestData) :
    lpNorm (testOperator d) 1 (gaussianReal 0 2) ≤
      Real.sqrt Real.pi * lpNorm (testEmbedding d) 1 gaussianMeanMeasure := by
  have hinput : lpNorm (testEmbedding d) 1 gaussianMeanMeasure =
      (∫ x, ‖(d.1 : ℝ → ℂ) x‖ ∂gaussianReal 0 2) + ‖d.2‖ := by
    rw [lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _)]
    change (∫ a, ‖((gaussianMeanData_memLp (test_memLp d) d.2).toLp
      (gaussianMeanData d.1 d.2)) a‖ ∂gaussianMeanMeasure) = _
    have hnorm := (gaussianMeanData_memLp (test_memLp d) d.2).coeFn_toLp.fun_comp norm
    simp only [Function.comp_def] at hnorm
    rw [integral_congr_ae hnorm]
    have hi : Integrable (gaussianMeanData d.1 d.2) gaussianMeanMeasure :=
      memLp_one_iff_integrable.mp
        ((gaussianMeanData_memLp (test_memLp d) d.2).mono_exponent (p := 1) (by norm_num))
    rw [integral_meanMeasure hi.norm]
    rfl
  have houtput : lpNorm (testOperator d) 1 (gaussianReal 0 2) =
      ∫ x, ‖gaussianCenteredPrimitive d.1 x + d.2‖ ∂gaussianReal 0 2 := by
    rw [lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _)]
    exact integral_congr_ae ((output_memLp d).coeFn_toLp.fun_comp norm)
  rw [hinput, houtput]
  have he := (gaussianCenteredPrimitive_integral_norm_add_le
    d.1.property.1.continuous d.1.property.2 d.2).2.2
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (norm_nonneg d.2)]

/-- The L1 estimate holds for every L2 input of the same genuine extension. -/
theorem gaussianPrimitiveL2_l1_le (f : Lp ℂ 2 gaussianMeanMeasure) :
    lpNorm (gaussianPrimitiveL2 f) 1 (gaussianReal 0 2) ≤
      Real.sqrt Real.pi * lpNorm f 1 gaussianMeanMeasure := by
  have hc1 : Continuous (fun f : Lp ℂ 2 gaussianMeanMeasure =>
      lpNorm (gaussianPrimitiveL2 f) 1 (gaussianReal 0 2)) := by
    simpa only [Function.comp_def, norm_l2ToL1] using
      ((l2ToL1 (gaussianReal 0 2)).continuous.comp gaussianPrimitiveL2.continuous).norm
  have hc2 : Continuous (fun f : Lp ℂ 2 gaussianMeanMeasure =>
      Real.sqrt Real.pi * lpNorm f 1 gaussianMeanMeasure) := by
    simpa only [norm_l2ToL1] using
      (l2ToL1 gaussianMeanMeasure).continuous.norm.const_mul (Real.sqrt Real.pi)
  refine dense_testEmbedding.induction_on f (isClosed_le hc1 hc2) fun d => ?_
  have he : gaussianPrimitiveL2 (testEmbedding d) = testOperator d :=
    LinearMap.extendOfNorm_eq dense_testEmbedding ⟨Real.sqrt 2, testOperator_bound⟩ d
  rw [he]
  exact testOperator_l1_bound d

end RicciFlow.Analysis.Gaussian
