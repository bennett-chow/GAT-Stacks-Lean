/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Actual logarithmic Hardy multiplication on native scalar H¹

A smooth positive scalar with an upper bound on its actual Laplacian gives a bounded
weighted scalar L² multiplier. No volume, properness or total Lyapunov energy bound is used.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [SigmaCompactSpace M] in
private lemma compact_of_zero (z f : M → ℝ) (hz : HasCompactSupport z)
    (h : ∀ x, z x = 0 → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact hz
  intro x hx
  apply subset_tsupport z
  intro he
  exact hx (h x he)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma grad_pair_cont (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
  TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩)

private lemma core_gradient_integrable (g : SmoothRiemannianMetric I M)
    (z : M → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hc : HasCompactSupport z) :
    Integrable (fun x => g.inner x (gradFun g z x) (gradFun g z x))
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply (grad_pair_cont g z z hz hz).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hn
  have hg : gradFun g z x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset g z hne)
  exact hx (by simp only [hg, map_zero])

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma quotient_gradient (g : SmoothRiemannianMetric I M)
    (ell z : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell)
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hne : ∀ x, ell x ≠ 0) (x : M) :
    gradFun g (fun y => z y ^ 2 / ell y) x =
      (2 * z x / ell x) • gradFun g z x - (z x ^ 2 / ell x ^ 2) • gradFun g ell x := by
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun y => (ell y)⁻¹) := hell.inv₀ hne
  have hz2 := hz.pow 2
  have hgi : gradFun g (fun y => (ell y)⁻¹) x =
      (-(1 : ℝ) / ell x ^ 2) • gradFun g ell x := by
    have hd := (hasDerivAt_id (ell x)).inv (hne x)
    simpa only [hd.deriv, Pi.inv_apply, id_eq] using
      gradFun_comp g hd.differentiableAt (hell.mdifferentiableAt (by simp))
  have hgz : gradFun g (fun y => z y ^ 2) x = (2 * z x) • gradFun g z x := by
    have hd := (hasDerivAt_id (z x)).pow 2
    simpa only [hd.deriv, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      using gradFun_comp g hd.differentiableAt (hz.mdifferentiableAt (by simp))
  simp only [div_eq_mul_inv]
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
    (hz2.mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp)), hgi, hgz]
  simp only [smul_smul, div_eq_mul_inv]
  module

/-- Compact tests satisfy the actual physical logarithmic Hardy inequality. -/
theorem scalarHardy_compact (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (z : M → ℝ) (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hc : HasCompactSupport z) :
    Integrable (fun x => z x ^ 2 / ell x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => z x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) /
      ell x ^ 2) (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => z x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) 2
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, z x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      2 * C * (∫ x, z x ^ 2 / ell x ∂riemannianVolumeMeasure I M g) +
        4 * ∫ x, g.inner x (gradFun g z x) (gradFun g z x)
          ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => g.inner x (gradFun g ell x) (gradFun g ell x)
  let e := fun x => g.inner x (gradFun g z x) (gradFun g z x)
  let r := fun x => g.inner x (gradFun g ell x) (gradFun g z x)
  let m := fun x => z x ^ 2 / ell x
  let w := fun x => z x ^ 2 * q x / ell x ^ 2
  let cross := fun x => 2 * z x / ell x * r x
  have hn x : ell x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos x))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : ContMDiff I 𝓘(ℝ) ∞ m := (hz.pow 2).div₀ hell hn
  have hmc : HasCompactSupport m := compact_of_zero z m hc (by intro x hx; simp [m, hx])
  have hmi : Integrable m μ := hm.continuous.integrable_of_hasCompactSupport hmc
  have hwi : Integrable w μ :=
    (((hz.continuous.pow 2).mul (grad_pair_cont g ell ell hell hell)).div
      (hell.continuous.pow 2) (fun x => pow_ne_zero 2 (hn x))).integrable_of_hasCompactSupport
        (compact_of_zero z w hc (by intro x hx; simp [w, hx]))
  have hmem : MemLp (fun x => z x / ell x * Real.sqrt (q x)) 2 μ :=
    ((hz.continuous.div hell.continuous hn).mul
      (Real.continuous_sqrt.comp (grad_pair_cont g ell ell hell hell))).memLp_of_hasCompactSupport
        (compact_of_zero z _ hc (by intro x hx; simp [hx]))
  have hei : Integrable e μ := core_gradient_integrable g z hz hc
  have hri : Integrable cross μ :=
    ((((continuous_const.mul hz.continuous).div hell.continuous hn).mul
      (grad_pair_cont g ell z hell hz))).integrable_of_hasCompactSupport
        (compact_of_zero z cross hc (by intro x hx; simp [cross, hx]))
  have hdi : Integrable (fun x => m x * ΔG g ⟨ell, hell⟩ x) μ :=
    (hm.continuous.mul (Δ_g_contMDiff g ⟨ell, hell⟩).continuous).integrable_of_hasCompactSupport
      hmc.mul_right
  let X := smoothSmul m hm (gradG g ⟨ell, hell⟩)
  have hX : HasCompactSupport X := by
    apply HasCompactSupport.of_support_subset_isCompact hmc
    intro x hx
    apply subset_tsupport m
    intro hm0
    exact hx (by change m x • gradFun g ell x = 0; rw [hm0, zero_smul])
  have hd x : divergenceG g X x = m x * ΔG g ⟨ell, hell⟩ x + cross x - w x := by
    rw [divergence_g_smoothSmul]
    have ha := tangentSectionAction_eq_inner_grad_g g ⟨m, hm⟩ (gradG g ⟨ell, hell⟩) x
    change tangentSectionAction (gradG g ⟨ell, hell⟩) m x =
      g.inner x (gradFun g ell x) (gradFun g m x) at ha
    rw [ha]
    change m x * ΔG g ⟨ell, hell⟩ x + g.inner x (gradFun g ell x)
      (gradFun g (fun y => z y ^ 2 / ell y) x) = _
    rw [quotient_gradient g ell z hell hz hn x]
    simp only [map_sub, map_smul, smul_eq_mul, m, cross, w, r, q]
    ring
  have hint : (∫ x, w x ∂μ) =
      (∫ x, m x * ΔG g ⟨ell, hell⟩ x ∂μ) + ∫ x, cross x ∂μ := by
    have ht := integral_divergence_eq_zero_of_hasCompactSupport g X hX
    simp_rw [hd] at ht
    have ht1 := integral_sub (hdi.add hri) hwi
    have ht2 := integral_add hdi hri
    simp only [Pi.add_apply] at ht1 ht2
    change (∫ x, m x * ΔG g ⟨ell, hell⟩ x + cross x - w x ∂μ) = 0 at ht
    linarith
  have hfirst : (∫ x, m x * ΔG g ⟨ell, hell⟩ x ∂μ) ≤ C * ∫ x, m x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hdi (hmi.const_mul C)
    intro x
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hlap x)
      (div_nonneg (sq_nonneg _) (le_trans zero_le_one (hpos x)))
  have hcross : (∫ x, cross x ∂μ) ≤ 2 * (∫ x, e x ∂μ) + (1 / 2) * ∫ x, w x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hei.const_mul 2) (hwi.const_mul (1 / 2))]
    apply integral_mono hri ((hei.const_mul 2).add (hwi.const_mul (1 / 2)))
    intro x
    have heq : 4 * e x - 2 * cross x + w x =
        g.inner x ((2 : ℝ) • gradFun g z x - (z x / ell x) • gradFun g ell x)
          ((2 : ℝ) • gradFun g z x - (z x / ell x) • gradFun g ell x) := by
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      rw [g.symm x (gradFun g z x) (gradFun g ell x)]
      dsimp only [e, cross, w, r, q]
      ring
    have hn0 : 0 ≤ 4 * e x - 2 * cross x + w x := by
      rw [heq]
      exact metric_inner_self_nonneg g x _
    change cross x ≤ 2 * e x + (1 / 2) * w x
    linarith
  refine ⟨hmi, hwi, hmem, ?_⟩
  change (∫ x, w x ∂μ) ≤ 2 * C * (∫ x, m x ∂μ) + 4 * ∫ x, e x ∂μ
  linarith

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem core_scalar_compact (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) : HasCompactSupport (TensorRSField.scalar0 S.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toFun
  rw [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ)) Fin.elim0 = 0
  rw [hzero]
  rfl

private theorem hardyCoreMem (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) (S : SmoothCcTensorH1 g 0 0) :
    MemLp (fun x => TensorRSField.scalar0 S.toCcTensor.toSection x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) 2
        (riemannianVolumeMeasure I M g) :=
  (scalarHardy_compact g ell hell hpos C hlap _ (TensorRSField.scalar0_smooth _)
    (core_scalar_compact g S.toCcTensor)).2.2.1

private def hardyCoreLinear (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) :
    SmoothCcTensorH1 g 0 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun S := (hardyCoreMem g ell hell hpos C hlap S).toLp _
  map_add' S T := by
    apply Lp.ext
    filter_upwards [(hardyCoreMem g ell hell hpos C hlap (S + T)).coeFn_toLp,
      (hardyCoreMem g ell hell hpos C hlap S).coeFn_toLp,
      (hardyCoreMem g ell hell hpos C hlap T).coeFn_toLp,
      Lp.coeFn_add ((hardyCoreMem g ell hell hpos C hlap S).toLp _)
        ((hardyCoreMem g ell hell hpos C hlap T).toLp _)] with x hst hs ht hadd
    simp only [Pi.add_apply] at hadd
    rw [hadd, hst, hs, ht]
    simp only [SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add,
      TensorRSField.scalar0_add, Pi.add_apply]
    ring
  map_smul' c S := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(hardyCoreMem g ell hell hpos C hlap (c • S)).coeFn_toLp,
      (hardyCoreMem g ell hell hpos C hlap S).coeFn_toLp,
      Lp.coeFn_smul c ((hardyCoreMem g ell hell hpos C hlap S).toLp _)] with x hcs hs hsmul
    simp only [Pi.smul_apply] at hsmul
    rw [hsmul, hcs, hs]
    simp only [SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
      TensorRSField.scalar0_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma hardyCore_norm_sq (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) (S : SmoothCcTensorH1 g 0 0) :
    ‖hardyCoreLinear g ell hell hpos C hlap S‖ ^ 2 =
      ∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2 *
        g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
        ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hardyCoreMem g ell hell hpos C hlap S).coeFn_toLp] with x hx
  change ⟪(hardyCoreMem g ell hell hpos C hlap S).toLp _ x,
    (hardyCoreMem g ell hell hpos C hlap S).toLp _ x⟫_ℝ = _
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
    Real.sq_sqrt (metric_inner_self_nonneg g x _)]
  ring

private lemma hardyCore_bound_sq (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖hardyCoreLinear g ell hell hpos C hlap S‖ ^ 2 ≤ (2 * C + 4) * ‖S‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let z := TensorRSField.scalar0 S.toCcTensor.toSection
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := TensorRSField.scalar0_smooth _
  have h := scalarHardy_compact g ell hell hpos C hlap z hz
    (core_scalar_compact g S.toCcTensor)
  have hzi : Integrable (fun x => z x ^ 2) μ :=
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).integrable_sq
  have hm : (∫ x, z x ^ 2 / ell x ∂μ) ≤ ∫ x, z x ^ 2 ∂μ :=
    integral_mono h.1 hzi (fun x => div_le_self (sq_nonneg _) (hpos x))
  have hn : ‖S‖ ^ 2 = (∫ x, z x ^ 2 ∂μ) +
      ∫ x, g.inner x (gradFun g z x) (gradFun g z x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
    simp only [pow_two, z, μ]
  rw [hardyCore_norm_sq]
  have h1 := h.2.2.2
  change (∫ x, z x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2 ∂μ)
    ≤ (2 * C + 4) * ‖S‖ ^ 2
  have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * C by positivity)
  have hu : 0 ≤ ∫ x, z x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have he : 0 ≤ ∫ x, g.inner x (gradFun g z x) (gradFun g z x) ∂μ :=
    integral_nonneg (fun x => metric_inner_self_nonneg g x _)
  nlinarith [mul_nonneg hC he]

private def hardyCoreContinuous (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) :
    SmoothCcTensorH1 g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (hardyCoreLinear g ell hell hpos C hlap).mkContinuous (Real.sqrt (2 * C + 4)) (by
    intro S
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hardyCore_bound_sq g ell hell hpos C hC hlap S)

/-- The canonical actual logarithmic weighted multiplier, produced by core completion. -/
def scalarH1Hardy (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (hardyCoreContinuous g ell hell hpos C hC hlap).fromCompletion

/-- On every genuine compact core the multiplier is the physical weighted scalar class. -/
theorem scalarH1Hardy_core (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (S : SmoothCcTensorH1 g 0 0) :
    (fun x => scalarH1Hardy g ell hell hpos C hC hlap
      (smoothToTensorH1Compl g 0 0 S) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => TensorRSField.scalar0 S.toCcTensor.toSection x / ell x *
        Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) := by
  change (fun x => (hardyCoreContinuous g ell hell hpos C hC hlap).fromCompletion
    (S : TensorH1Compl g 0 0) x) =ᵐ[_] _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact (hardyCoreMem g ell hell hpos C hlap S).coeFn_toLp

/-- Safe quantitative norm control on the entire native completion. -/
theorem scalarH1Hardy_norm_sq_le (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1Hardy g ell hell hpos C hC hlap a‖ ^ 2 ≤ (2 * C + 4) * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((scalarH1Hardy g ell hell hpos C hC hlap).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  change ‖(hardyCoreContinuous g ell hell hpos C hC hlap).fromCompletion S‖ ^ 2 ≤ _
  rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
  exact hardyCore_bound_sq g ell hell hpos C hC hlap S

private lemma exists_core_sequence (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  have hd := UniformSpace.Completion.denseRange_coe
    (α := SmoothCcTensorH1 g 0 0) a
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hd
  choose S hS using hu
  refine ⟨S, hlim.congr' (Eventually.of_forall (fun n => ?_))⟩
  exact (hS n).symm

/-- The completed Hardy multiplier is the actual weighted scalar representative. -/
theorem scalarH1Hardy_realization (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1Hardy g ell hell hpos C hC hlap a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x / ell x *
        Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) := by
  let μ := riemannianVolumeMeasure I M g
  let W := scalarH1Hardy g ell hell hpos C hC hlap
  let J := scalarH1ToL2 g
  obtain ⟨S, hS⟩ := exists_core_sequence g a
  let b := fun n => smoothToTensorH1Compl g 0 0 (S n)
  have hJ : Tendsto (fun n => J (b n)) atTop (𝓝 (J a)) :=
    J.continuous.continuousAt.tendsto.comp hS
  have hW : Tendsto (fun n => W (b n)) atTop (𝓝 (W a)) :=
    W.continuous.continuousAt.tendsto.comp hS
  obtain ⟨r, hr, hrat⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
  obtain ⟨k, hk, hkat⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hW.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  have he n : (fun x => W (b n) x) =ᵐ[μ] (fun x => J (b n) x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) := by
    have hj : (fun x => J (b n) x) =ᵐ[μ]
        TensorRSField.scalar0 (S n).toCcTensor.toSection := by
      dsimp only [J, b]
      rw [scalarH1ToL2_smoothToTensorH1Compl]
      exact (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).coeFn_toLp
    filter_upwards [scalarH1Hardy_core g ell hell hpos C hC hlap (S n), hj] with x hw hjx
    rw [hw, hjx]
  filter_upwards [hrat, hkat, ae_all_iff.mpr he] with x hj hw heq
  have ht := ((hj.comp hk.tendsto_atTop).div_const (ell x)).mul_const
    (Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x)))
  exact tendsto_nhds_unique hw (ht.congr' (.of_forall (fun n => (heq (r (k n))).symm)))

/-- The actual raw Hardy-weighted scalar belongs to physical L² for every native input. -/
theorem scalarH1Hardy_memLp (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    MemLp (fun x => scalarH1ToL2 g a x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) 2
        (riemannianVolumeMeasure I M g) :=
  (Lp.memLp (scalarH1Hardy g ell hell hpos C hC hlap a)).ae_eq
    (scalarH1Hardy_realization g ell hell hpos C hC hlap a)

/-- Exact physical weighted mass equals the actual L² norm of the produced output. -/
theorem scalarH1Hardy_energy (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2)
      (riemannianVolumeMeasure I M g) ∧
    ‖scalarH1Hardy g ell hell hpos C hC hlap a‖ ^ 2 =
      ∫ x, (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) /
        ell x ^ 2 ∂riemannianVolumeMeasure I M g := by
  have he x : (scalarH1ToL2 g a x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) ^ 2 =
      (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) /
        ell x ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (metric_inner_self_nonneg g x _)]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [he] using (scalarH1Hardy_memLp g ell hell hpos C hC hlap a).integrable_sq
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [scalarH1Hardy_realization g ell hell hpos C hC hlap a] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, he]

/-- Operator norm control is inherited from the actual compact-core Hardy estimate. -/
theorem scalarH1Hardy_opNorm_le (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C) :
    ‖scalarH1Hardy g ell hell hpos C hC hlap‖ ≤ Real.sqrt (2 * C + 4) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact scalarH1Hardy_norm_sq_le g ell hell hpos C hC hlap a

/-- The actual weighted scalar realization uniquely determines the continuous native map. -/
theorem scalarH1Hardy_unique (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (U : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hU : ∀ a, (fun x => U a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x / ell x *
        Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x)))) :
    U = scalarH1Hardy g ell hell hpos C hC hlap := by
  apply ContinuousLinearMap.ext
  intro a
  exact Lp.ext ((hU a).trans (scalarH1Hardy_realization g ell hell hpos C hC hlap a).symm)


omit [I.Boundaryless] in
private lemma bounded_mul_memLp (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hk : Continuous k) (hb : ∀ x, |k x| ≤ 1)
    {u : M → ℝ} (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => k x * u x) 2 (riemannianVolumeMeasure I M g) :=
  (memLp_top_of_bound hk.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))).fun_mul hu

private def boundedScalarLpMul (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hk : Continuous k) (hb : ∀ x, |k x| ≤ 1) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  let F := fun u : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
    (bounded_mul_memLp g k hk hb (Lp.memLp u)).toLp (fun x => k x * u x)
  let T : Lp ℝ 2 (riemannianVolumeMeasure I M g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g k hk hb (Lp.memLp (u + v))).coeFn_toLp,
          (bounded_mul_memLp g k hk hb (Lp.memLp u)).coeFn_toLp,
          (bounded_mul_memLp g k hk hb (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)] with x hx hu hv huv hF
        rw [hF]
        dsimp only [Pi.add_apply, F]
        rw [hx, hu, hv, huv]
        simp only [Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g k hk hb (Lp.memLp (c • u))).coeFn_toLp,
          (bounded_mul_memLp g k hk hb (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)] with x hx hu hcu hF
        rw [hF]
        dsimp only [Pi.smul_apply, F]
        rw [hx, hu, hcu]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  exact T.mkContinuous 1 (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(bounded_mul_memLp g k hk hb (Lp.memLp u)).coeFn_toLp] with x hx
    change ‖F u x‖ ≤ 1 * ‖u x‖
    rw [hx, norm_mul, Real.norm_eq_abs (k x)]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma massWeight_continuous (ell : M → ℝ) (hell : Continuous ell)
    (hpos : ∀ x, 1 ≤ ell x) : Continuous (fun x => (Real.sqrt (ell x))⁻¹) :=
  hell.sqrt.inv₀ (fun x => ne_of_gt (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (hpos x))))

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma massWeight_bound (ell : M → ℝ) (hpos : ∀ x, 1 ≤ ell x) :
    ∀ x, |(Real.sqrt (ell x))⁻¹| ≤ 1 := by
  intro x
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply inv_le_one_of_one_le₀
  have hs := Real.sq_sqrt (le_trans zero_le_one (hpos x))
  have hn := Real.sqrt_nonneg (ell x)
  nlinarith [hpos x]

private def massLp (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  boundedScalarLpMul g _ (massWeight_continuous ell hell.continuous hpos)
    (massWeight_bound ell hpos)

omit [I.Boundaryless] in
private lemma massLp_realization (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (fun x => massLp g ell hell hpos u x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (Real.sqrt (ell x))⁻¹ * u x) :=
  (bounded_mul_memLp g _ (massWeight_continuous ell hell.continuous hpos)
    (massWeight_bound ell hpos) (Lp.memLp u)).coeFn_toLp

omit [I.Boundaryless] in
private lemma massLp_energy (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => u x ^ 2 / ell x) (riemannianVolumeMeasure I M g) ∧
    ‖massLp g ell hell hpos u‖ ^ 2 =
      ∫ x, u x ^ 2 / ell x ∂riemannianVolumeMeasure I M g := by
  have he x : ((Real.sqrt (ell x))⁻¹ * u x) ^ 2 = u x ^ 2 / ell x := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_trans zero_le_one (hpos x))]
    simp only [div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · have hi := (bounded_mul_memLp g _ (massWeight_continuous ell hell.continuous hpos)
      (massWeight_bound ell hpos) (Lp.memLp u)).integrable_sq
    simpa only [he] using hi
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [massLp_realization g ell hell hpos u] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, he]

/-- The normalized scalar mass is finite on the full native scalar completion. -/
theorem scalarH1Hardy_mass_integrable (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 / ell x)
      (riemannianVolumeMeasure I M g) :=
  (massLp_energy g ell hell hpos (scalarH1ToL2 g a)).1

omit [I.Boundaryless] in
private lemma scalarLp_norm_sq (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext x
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma hardy_sharp_closed (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1Hardy g ell hell hpos C hC hlap a‖ ^ 2 ≤
      2 * C * ‖massLp g ell hell hpos (scalarH1ToL2 g a)‖ ^ 2 +
        4 * (‖a‖ ^ 2 - ‖scalarH1ToL2 g a‖ ^ 2) := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((scalarH1Hardy g ell hell hpos C hC hlap).continuous.norm.pow 2)
      ((continuous_const.mul
        (((massLp g ell hell hpos).continuous.comp (scalarH1ToL2 g).continuous).norm.pow 2)).add
        (continuous_const.mul ((continuous_norm.pow 2).sub
          ((scalarH1ToL2 g).continuous.norm.pow 2))))) ?_
  intro S
  let z := TensorRSField.scalar0 S.toCcTensor.toSection
  have hj : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x)
      =ᵐ[riemannianVolumeMeasure I M g] z := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  have hmass : ‖massLp g ell hell hpos
      (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S))‖ ^ 2 =
      ∫ x, z x ^ 2 / ell x ∂riemannianVolumeMeasure I M g := by
    rw [(massLp_energy g ell hell hpos _).2]
    exact integral_congr_ae (hj.mono (fun x hx => by dsimp only at hx ⊢; rw [hx]))
  have hjnorm : ‖scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S)‖ ^ 2 =
      ∫ x, z x ^ 2 ∂riemannianVolumeMeasure I M g := by
    rw [scalarLp_norm_sq]
    exact integral_congr_ae (hj.mono (fun x hx => by dsimp only at hx ⊢; rw [hx]))
  have hnorm : ‖S‖ ^ 2 = (∫ x, z x ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g z x) (gradFun g z x) ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
    simp only [pow_two, z]
  change ‖(hardyCoreContinuous g ell hell hpos C hC hlap).fromCompletion S‖ ^ 2 ≤ _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change ‖hardyCoreLinear g ell hell hpos C hlap S‖ ^ 2 ≤ _
  change ‖massLp g ell hell hpos (scalarH1ToL2 g (S : TensorH1Compl g 0 0))‖ ^ 2 = _ at hmass
  change ‖scalarH1ToL2 g (S : TensorH1Compl g 0 0)‖ ^ 2 = _ at hjnorm
  rw [hardyCore_norm_sq, hmass, hjnorm, UniformSpace.Completion.norm_coe]
  have hh := (scalarHardy_compact g ell hell hpos C hlap z
    (TensorRSField.scalar0_smooth _) (core_scalar_compact g S.toCcTensor)).2.2.2
  dsimp only [z] at hnorm hh ⊢
  linarith

/-- Sharp physical Hardy inequality on every native H¹ element, with coefficients 2C and 4. -/
theorem scalarH1Hardy_sharp (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    (∫ x, (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) /
      ell x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      2 * C * (∫ x, (scalarH1ToL2 g a x) ^ 2 / ell x ∂riemannianVolumeMeasure I M g) +
        4 * ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
          ∂riemannianVolumeMeasure I M g := by
  have h := hardy_sharp_closed g ell hell hpos C hC hlap a
  rw [(scalarH1Hardy_energy g ell hell hpos C hC hlap a).2,
    (massLp_energy g ell hell hpos _).2, (scalarGlobalGradient_energy g a).2.2] at h
  linarith

/-- A coarse scalar-L² bound retaining the exact gradient coefficient. -/
theorem scalarH1Hardy_coarse (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) :
    (∫ x, (scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) /
      ell x ^ 2 ∂riemannianVolumeMeasure I M g) ≤ 2 * C * ‖scalarH1ToL2 g a‖ ^ 2 +
        4 * ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
          ∂riemannianVolumeMeasure I M g := by
  have hm := integral_mono (scalarH1Hardy_mass_integrable g ell hell hpos a)
    (Lp.memLp (scalarH1ToL2 g a)).integrable_sq
    (fun x => div_le_self (sq_nonneg (scalarH1ToL2 g a x)) (hpos x))
  rw [← scalarLp_norm_sq] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * C by positivity)
  have hsharp := scalarH1Hardy_sharp g ell hell hpos C hC hlap a
  linarith


/-- Any raw scalar representative has the same finite weighted energy and L² realization. -/
theorem scalarH1Hardy_representative (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) (u : M → ℝ)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x)) :
    MemLp (fun x => u x / ell x * Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x)))
      2 (riemannianVolumeMeasure I M g) ∧
    (fun x => scalarH1Hardy g ell hell hpos C hC hlap a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x / ell x * Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) ∧
    Integrable (fun x => u x ^ 2 / ell x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => u x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2)
      (riemannianVolumeMeasure I M g) ∧
    ‖scalarH1Hardy g ell hell hpos C hC hlap a‖ ^ 2 = ∫ x,
      u x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
        ∂riemannianVolumeMeasure I M g := by
  have hw : (fun x => scalarH1ToL2 g a x / ell x *
      Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x / ell x * Real.sqrt (g.inner x (gradFun g ell x) (gradFun g ell x))) :=
    hu.symm.mono (fun x hx => by dsimp only at hx ⊢; rw [hx])
  have hm : (fun x => (scalarH1ToL2 g a x) ^ 2 / ell x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x ^ 2 / ell x) :=
    hu.symm.mono (fun x hx => by dsimp only at hx ⊢; rw [hx])
  have he : (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2) :=
    hu.symm.mono (fun x hx => by dsimp only at hx ⊢; rw [hx])
  exact ⟨(scalarH1Hardy_memLp g ell hell hpos C hC hlap a).ae_eq hw,
    (scalarH1Hardy_realization g ell hell hpos C hC hlap a).trans hw,
    (scalarH1Hardy_mass_integrable g ell hell hpos a).congr hm,
    (scalarH1Hardy_energy g ell hell hpos C hC hlap a).1.congr he,
    (scalarH1Hardy_energy g ell hell hpos C hC hlap a).2.trans (integral_congr_ae he)⟩

/-- Every convergent genuine core sequence has finite all-index weighted errors tending to zero. -/
theorem scalarH1Hardy_core_tendsto (g : SmoothRiemannianMetric I M)
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (C : ℝ) (hC : 0 ≤ C) (hlap : ∀ x, ΔG g ⟨ell, hell⟩ x ≤ C)
    (a : TensorH1Compl g 0 0) (S : ℕ → SmoothCcTensorH1 g 0 0)
    (hS : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a)) :
    Tendsto (fun n => scalarH1Hardy g ell hell hpos C hC hlap
      (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 (scalarH1Hardy g ell hell hpos C hC hlap a)) ∧
    (∀ n, Integrable (fun x => (TensorRSField.scalar0 (S n).toCcTensor.toSection x -
      scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      ‖scalarH1Hardy g ell hell hpos C hC hlap (smoothToTensorH1Compl g 0 0 (S n)) -
        scalarH1Hardy g ell hell hpos C hC hlap a‖ ^ 2 = ∫ x,
          (TensorRSField.scalar0 (S n).toCcTensor.toSection x - scalarH1ToL2 g a x) ^ 2 *
            g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
              ∂riemannianVolumeMeasure I M g) ∧
    Tendsto (fun n => ∫ x, (TensorRSField.scalar0 (S n).toCcTensor.toSection x -
      scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  let W := scalarH1Hardy g ell hell hpos C hC hlap
  let b := fun n => smoothToTensorH1Compl g 0 0 (S n)
  have ht : Tendsto (fun n => W (b n)) atTop (𝓝 (W a)) :=
    W.continuous.continuousAt.tendsto.comp hS
  have hi n : Integrable (fun x => (TensorRSField.scalar0 (S n).toCcTensor.toSection x -
      scalarH1ToL2 g a x) ^ 2 * g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2)
        (riemannianVolumeMeasure I M g) ∧
      ‖W (b n) - W a‖ ^ 2 = ∫ x,
        (TensorRSField.scalar0 (S n).toCcTensor.toSection x - scalarH1ToL2 g a x) ^ 2 *
          g.inner x (gradFun g ell x) (gradFun g ell x) / ell x ^ 2
            ∂riemannianVolumeMeasure I M g := by
    have hj : (fun x => scalarH1ToL2 g (b n) x) =ᵐ[riemannianVolumeMeasure I M g]
        TensorRSField.scalar0 (S n).toCcTensor.toSection := by
      dsimp only [b]
      rw [scalarH1ToL2_smoothToTensorH1Compl]
      exact (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).coeFn_toLp
    have he : (fun x => TensorRSField.scalar0 (S n).toCcTensor.toSection x - scalarH1ToL2 g a x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g (b n - a) x) := by
      rw [map_sub]
      filter_upwards [hj, Lp.coeFn_sub (scalarH1ToL2 g (b n)) (scalarH1ToL2 g a)] with x hx hy
      dsimp only [Pi.sub_apply] at hy
      rw [hy, hx]
    have h := scalarH1Hardy_representative g ell hell hpos C hC hlap (b n - a) _ he
    refine ⟨h.2.2.2.1, ?_⟩
    simpa only [map_sub, W] using h.2.2.2.2
  refine ⟨ht, hi, ?_⟩
  have hlim : Tendsto (fun n => ‖W (b n) - W a‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (ht.sub (tendsto_const_nhds (x := W a))).norm.pow 2
  exact hlim.congr' (Eventually.of_forall (fun n => (hi n).2))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
