/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardJet
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral

/-! # Tangential averaging inside a regular level chart -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.DivergenceTheorem

/-- A smooth tangential kernel of mass one with fixed compact support. -/
def nativeTangentialKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.closedBall 0 1 ∧ (∀ y, 0 ≤ φ y) ∧ (∫ y, φ y) = 1

/-- Existence, including when the tangential factor has dimension zero. -/
def nativeKernelContract (n : ℕ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, nativeTangentialKernel φ

/-- The translation has zero normal component. -/
def nativeTangentMean {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (e : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin n) → Y)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) : Y :=
  ∫ y, φ y • f (z + (0, e • y))

/-- An unweighted squared difference integrated on the unit ball. -/
def nativeTangentOsc {n : ℕ} {Y : Type} [NormedAddCommGroup Y] (e : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → Y) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in Metric.closedBall 0 1, ‖f (z + (0, e • y)) - f z‖ ^ 2

/-- Smoothness, differentiation under the integral and strong convergence
for the very same kernel, at small positive scales. -/
def nativeTangentMeanContract (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, nativeTangentialKernel φ →
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (f : X → Y), ContinuousOn f H →
    (ContDiffOn ℝ ∞ f H → ∀ e : ℝ, ContDiffOn ℝ ∞ (nativeTangentMean φ e f) H ∧
      ∀ z ∈ H, fderiv ℝ (nativeTangentMean φ e f) z = nativeTangentMean φ e (fderiv ℝ f) z) ∧
    (Integrable (fun z => ‖f z‖ ^ 2) ν → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ e ∈ Ioo 0 δ,
        let E := fun z => ‖nativeTangentMean φ e f z - f z‖ ^ 2
        Integrable (nativeTangentOsc e f) ν ∧ (∫ z, nativeTangentOsc e f z ∂ν) ≤ ε ∧
        Integrable E ν ∧ (∫ z, E z ∂ν) ≤ ε)

/-- Pointwise commutator. The second-order part cancels on constant
covectors. The drift also contributes a small zeroth-order error on the
differential. The bound is uniform over the smoothing scale. -/
def nativeTangentCommutator (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, nativeTangentialKernel φ →
    ∀ (L : NativeInwardOperator n) (K : Set X), IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ (f : X → ℝ), tsupport f ⊆ K → ContDiffOn ℝ ∞ f H →
        ∀ e ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H,
          (nativeInwardApply L (nativeTangentMean φ e f) z -
            nativeTangentMean φ e (nativeInwardApply L f) z) ^ 2 ≤
          C * (nativeTangentOsc e (fderiv ℝ f) z + e ^ 2 * ‖fderiv ℝ f z‖ ^ 2)

/-- Regularity at a fixed positive smoothing scale. The data have only
one full derivative in L². The pure normal term is controlled by the
operator applied to the smoothed trial. -/
def nativeTangentRegularity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, nativeTangentialKernel φ →
    ∀ (L : NativeInwardOperator n) (f : X → ℝ), HasCompactSupport f → ContDiffOn ℝ ∞ f H →
    Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) ν → nativeFlatSliceCondition f →
    ∀ e ∈ Ioo (0 : ℝ) 1,
      let u := nativeTangentMean φ e f
      Integrable (fun z => u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2 + nativeInwardApply L u z ^ 2) ν →
      Integrable (nativeJetSquare u) ν ∧ nativeSmallJetSlices u

/-- The two estimates specific to the second-order terms complete the
ordinary regularization step. -/
def nativeTangentAssemblyContract (n : ℕ) : Prop :=
  nativeTangentCommutator n → nativeTangentRegularity n → nativeInwardRegularization n

/-- Normalize a nonnegative smooth bump supported inside the unit ball. -/
theorem native_tangential_kernel (n : ℕ) : nativeKernelContract n := by
  obtain ⟨f, hs, hc, hf, hn, h₀⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one)
  have hp : 0 ≤ f := fun x => (hn (mem_range_self x)).1
  have hi : 0 < ∫ y, f y := hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc hp (h₀.trans_ne one_ne_zero)
  refine ⟨fun y => (∫ t, f t)⁻¹ * f y, contDiff_const.mul hf, ?_, fun y =>
    mul_nonneg (inv_nonneg.mpr hi.le) (hp y), ?_⟩
  · refine (tsupport_comp_subset (g := fun a => (∫ t, f t)⁻¹ * a) (mul_zero _) f).trans ?_
    exact hs.trans Metric.ball_subset_closedBall
  · rw [integral_const_mul, inv_mul_cancel₀ hi.ne']

variable {n : ℕ}
local notation "Tang" => EuclideanSpace ℝ (Fin n)
local notation "Space" => ℝ × Tang
local notation "Half" => (Set.ofPred fun z : Space => 0 < Prod.fst z)
local notation "Vol" => (Measure.restrict volume Half)
local notation "BallY" => (Metric.closedBall (0 : Tang) 1)

section Smooth

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

private local instance : IsFiniteMeasure (volume : Measure BallY) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
    exact (isCompact_closedBall _ _).measure_lt_top

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private lemma mean_on_ball {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ) (e : ℝ)
    (f : Space → Y) (z : Space) :
    nativeTangentMean φ e f z = ∫ y : BallY, φ y • f (z + (0, e • (y : Tang))) := by
  rw [integral_subtype measurableSet_closedBall
    (fun y => φ y • f (z + (0, e • y)))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hy' : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφ.2.1 h))
  rw [hy', zero_smul]

private lemma shift_mem {z : Space} (hz : z ∈ Half) (e : ℝ) (y : Tang) :
    z + (0, e • y) ∈ Half := by
  change 0 < z.1 + 0
  rwa [add_zero]

private lemma mean_smooth {φ : Tang → ℝ} {f : Space → Y}
    (hφ : nativeTangentialKernel φ) (hf : ContDiffOn ℝ ∞ f Half)
    (e : ℝ) : ContDiffOn ℝ ∞ (nativeTangentMean φ e f) Half := by
  let Ω := Half ×ˢ (univ : Set Tang)
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have ha : ContDiff ℝ ∞ (fun p : Space × Tang => p.1 + ((0, e • p.2) : Space)) :=
    by fun_prop
  have hi : ContDiffOn ℝ ∞ (fun p : Space × Tang => φ p.2 • f (p.1 + (0, e • p.2))) Ω :=
    (hφ.1.comp contDiff_snd).contDiffOn.smul
      (hf.comp ha.contDiffOn fun p hp => shift_mem hp.1 e p.2)
  apply (contDiffOn_integral_subtype_of_isCompact ⊤ (isCompact_closedBall _ _) volume
    hh (hh.prod isOpen_univ) (prod_mono_right (subset_univ BallY)) hi).congr
  exact fun z _ => mean_on_ball hφ e f z

private lemma mean_derivative {φ : Tang → ℝ} {f : Space → Y}
    (hφ : nativeTangentialKernel φ) (hf : ContDiffOn ℝ ∞ f Half)
    (e : ℝ) (z : Space) (hz : z ∈ Half) :
    fderiv ℝ (nativeTangentMean φ e f) z = nativeTangentMean φ e (fderiv ℝ f) z := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  let A := fun (x : Space) (y : BallY) => φ y • f (x + (0, e • (y : Tang)))
  let D := fun (x : Space) (y : BallY) => φ y • fderiv ℝ f (x + (0, e • (y : Tang)))
  let s := fun p : Space × BallY => p.1 + ((0, e • (p.2 : Tang)) : Space)
  have hs : Continuous s := by unfold s; fun_prop
  have hm : MapsTo s (Half ×ˢ univ) Half := fun p hp => shift_mem hp.1 e p.2
  have hc : Continuous (fun p : Space × BallY => φ p.2) :=
    hφ.1.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha : ContinuousOn (fun p : Space × BallY => A p.1 p.2) (Half ×ˢ univ) :=
    hc.continuousOn.smul (hf.continuousOn.comp hs.continuousOn hm)
  have hd : ContinuousOn (fun p : Space × BallY => D p.1 p.2) (Half ×ˢ univ) :=
    hc.continuousOn.smul ((hf.continuousOn_fderiv_of_isOpen hh (by simp)).comp
      hs.continuousOn hm)
  have hv (x : Space) (hx : x ∈ Half) (y : BallY) :
      HasFDerivAt (fun t => A t y) (D x y) x := by
    have hp := (hf.contDiffAt (hh.mem_nhds (shift_mem hx e y))).differentiableAt (by simp)
    exact ((hasFDerivAt_comp_add_right _).mpr hp.hasFDerivAt).const_smul (φ y)
  have he : nativeTangentMean φ e f = fun x => ∫ y : BallY, A x y :=
    funext (mean_on_ball hφ e f)
  rw [he, mean_on_ball hφ]
  exact (hasFDerivAt_integral_compactOn volume hh A D ha hd hv z hz).fderiv

end Smooth

private lemma finite_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {h : X → ℝ} (hi : Integrable h μ)
    (hj : Integrable (fun x => h x ^ 2) μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ (μ.real univ + 1) * ∫ x, h x ^ 2 ∂μ := by
  let M := μ.real univ + 1
  let a := ∫ x, h x ∂μ
  have hp : 0 < M := by unfold M; positivity
  have hb (x : X) : 2 * M * a * h x ≤ M ^ 2 * h x ^ 2 + a ^ 2 := by
    nlinarith only [sq_nonneg (M * h x - a)]
  have hc : Integrable (fun _ : X => a ^ 2) μ := integrable_const _
  have hl := integral_mono (hi.const_mul (2 * M * a)) ((hj.const_mul (M ^ 2)).add hc) hb
  simp only [Pi.add_apply, integral_add (hj.const_mul (M ^ 2)) hc, integral_const_mul,
    integral_const, smul_eq_mul] at hl
  change 2 * M * a * a ≤ M ^ 2 * (∫ x, h x ^ 2 ∂μ) + μ.real univ * a ^ 2 at hl
  apply le_of_mul_le_mul_left _ hp
  change M * a ^ 2 ≤ M * (M * ∫ x, h x ^ 2 ∂μ)
  have he : μ.real univ = M - 1 := by unfold M; ring
  rw [he] at hl
  nlinarith only [hl, sq_nonneg a]

private lemma kernel_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Tang → Y} {h : Tang → ℝ} (hc : Continuous h)
    (hs : ∀ y ∉ BallY, g y = 0) {B : ℝ} (hb : ∀ y ∈ BallY, ‖g y‖ ≤ B * h y) :
    ‖∫ y, g y‖ ^ 2 ≤
      (B ^ 2 * (volume.real BallY + 1)) * ∫ y in BallY, h y ^ 2 := by
  have hk : IsCompact BallY := isCompact_closedBall _ _
  let _ : IsFiniteMeasure (volume.restrict BallY) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hi := hc.continuousOn.integrableOn_compact hk (μ := volume)
  have hj := (hc.pow 2).continuousOn.integrableOn_compact hk (μ := volume)
  have hle : ‖∫ y, g y‖ ≤ B * ∫ y in BallY, h y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul _) ((ae_restrict_mem hk.measurableSet).mono hb)
  have hl := finite_cauchy hi hj
  rw [Measure.real, Measure.restrict_apply_univ] at hl
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

private lemma mean_diff_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → Y} (hf : ContinuousOn f Half) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, ∀ z ∈ Half,
      ‖nativeTangentMean φ e f z - f z‖ ^ 2 ≤ C * nativeTangentOsc e f z := by
  have hk : IsCompact BallY := isCompact_closedBall _ _
  obtain ⟨B, hb⟩ := hk.bddAbove_image hφ.1.continuous.norm.continuousOn
  let A := B ^ 2 * (volume.real BallY + 1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A + 1, by positivity, fun e z hz => ?_⟩
  have hc : Continuous (fun y : Tang => f (z + (0, e • y))) :=
    hf.comp_continuous (f := fun y : Tang => z + (0, e • y)) (by fun_prop)
      (fun y => shift_mem hz e y)
  have hi : Integrable φ :=
    hφ.1.continuous.integrable_of_hasCompactSupport (hk.of_isClosed_subset
      (isClosed_tsupport _) hφ.2.1)
  have hs (y : Tang) (hy : y ∉ BallY) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hφ.2.1 h))
  have hj : Integrable (fun y => φ y • f (z + (0, e • y))) := by
    rw [← integrableOn_iff_integrable_of_support_subset
      (s := BallY) (fun y hy => Classical.byContradiction
        fun hy' => hy (by rw [hs y hy', zero_smul]))]
    exact (hφ.1.continuous.smul hc).continuousOn.integrableOn_compact hk
  have he : nativeTangentMean φ e f z - f z =
      ∫ y, φ y • (f (z + (0, e • y)) - f z) := by
    simp only [smul_sub, integral_sub hj (hi.smul_const (f z)), integral_smul_const,
      hφ.2.2.2, one_smul, nativeTangentMean]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (show 0 ≤ nativeTangentOsc e f z from integral_nonneg fun _ => sq_nonneg _))
  apply kernel_bound (B := B) (hc.sub continuous_const).norm
  · intro y hy
    rw [hs y hy, zero_smul]
  · intro y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb (mem_image_of_mem _ hy)) (norm_nonneg _)

private lemma fiber_estimate {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {H : Set X} {B : Set Y} (hk : MeasurableSet B)
    (hb : volume B ≠ ⊤) {g : X × Y → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (H ×ˢ B))) (hn : ∀ p, 0 ≤ g p)
    {C : ℝ} (h : ∀ y ∈ B, Integrable (fun x => g (x, y)) (volume.restrict H) ∧
      (∫ x in H, g (x, y)) ≤ C) :
    Integrable (fun x => ∫ y in B, g (x, y)) (volume.restrict H) ∧
      (∫ x in H, ∫ y in B, g (x, y)) ≤ volume.real B * C := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
  have hi : IntegrableOn (fun _ : Y => C) B := integrableOn_const hb
  have hi' : Integrable g ((volume.restrict H).prod (volume.restrict B)) := by
    refine (integrable_prod_iff' hm).mpr ⟨(ae_restrict_mem hk).mono fun y hy => (h y hy).1, ?_⟩
    apply hi.mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [ae_restrict_mem hk] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact (h y hy).2
  refine ⟨hi'.integral_prod_left, ?_⟩
  rw [← integral_prod g hi', integral_prod_symm g hi']
  have hle := integral_mono_ae hi'.integral_prod_right hi
    ((ae_restrict_mem hk).mono fun y hy => (h y hy).2)
  rwa [setIntegral_const, smul_eq_mul] at hle

private lemma shift_cont {Y : Type} [NormedAddCommGroup Y] {f : Space → Y}
    (hf : ContinuousOn f Half) (e : ℝ) :
    ContinuousOn (fun p : Space × Tang => f (p.1 + (0, e • p.2))) (Half ×ˢ BallY) :=
  hf.comp (f := fun p : Space × Tang => p.1 + (0, e • p.2)) (by fun_prop)
    (fun p hp => shift_mem hp.1 e p.2)

private lemma oscillation {Y : Type} [NormedAddCommGroup Y] {f : Space → Y}
    (hf : ContinuousOn f Half) (hi : Integrable (fun z => ‖f z‖ ^ 2) Vol)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo (0 : ℝ) δ, Integrable (nativeTangentOsc e f) Vol ∧
      (∫ z, nativeTangentOsc e f z ∂Vol) ≤ ε := by
  let V := volume.real BallY
  have hv : 0 ≤ V := measureReal_nonneg
  have hv' : 0 < V + 1 := by positivity
  obtain ⟨δ, hδ, hd⟩ := native_inward_shift n f hf hi _ (div_pos hε hv')
  refine ⟨δ, hδ, fun e he => ?_⟩
  let g := fun p : Space × Tang => ‖f (p.1 + (0, e • p.2)) - f p.1‖ ^ 2
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hg : ContinuousOn g (Half ×ˢ BallY) :=
    ((shift_cont hf e).sub (hf.comp continuousOn_fst fun _ hp => hp.1)).norm.pow 2
  have hm := hg.aestronglyMeasurable (μ := volume)
    (hh.measurableSet.prod measurableSet_closedBall)
  have hb (y : Tang) (hy : y ∈ BallY) : ‖((0, e • y) : Space)‖ < δ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_pos he.1]
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    exact (mul_le_of_le_one_right he.1.le hy').trans_lt he.2
  obtain ⟨h₁, h₂⟩ := fiber_estimate measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne hm (fun _ => sq_nonneg _)
    (C := ε / (V + 1)) (fun y hy => hd (0, e • y) le_rfl (hb y hy))
  refine ⟨h₁, h₂.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (show V ≤ V + 1 by linarith)
    (div_pos hε hv').le).trans_eq (mul_div_cancel₀ ε hv'.ne')

open private transfer_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity

private lemma mean_meas {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → Y} (hf : ContinuousOn f Half) (e : ℝ) :
    AEStronglyMeasurable (nativeTangentMean φ e f) Vol := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  let g := fun p : Space × Tang => φ p.2 • f (p.1 + (0, e • p.2))
  have hg : ContinuousOn g (Half ×ˢ BallY) :=
    (hφ.1.continuous.comp continuous_snd).continuousOn.smul (shift_cont hf e)
  have hm := hg.aestronglyMeasurable (μ := volume)
    (hh.measurableSet.prod measurableSet_closedBall)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
  refine hm.integral_prod_right'.congr (.of_forall fun z => ?_)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hy' : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφ.2.1 h))
  simp [g, hy']

/-- Tangential means preserve smoothness on the open side, differentiate
exactly, and converge strongly there. No boundary extension is differentiated. -/
theorem native_tangent_mean (n : ℕ) : nativeTangentMeanContract n := by
  unfold nativeTangentMeanContract
  intro X H ν φ hφ Y _ _ _ f hf
  refine ⟨fun hu e => ⟨mean_smooth hφ hu e, mean_derivative hφ hu e⟩, ?_⟩
  intro hi ε hε
  obtain ⟨C, hc, hb⟩ := mean_diff_bound hφ hf
  obtain ⟨δ, hδ, hd⟩ := oscillation hf hi (lt_min hε (div_pos hε hc))
  refine ⟨δ, hδ, fun e he => ?_⟩
  intro E
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  have hm : AEStronglyMeasurable E ν :=
    (((mean_meas hφ hf e).sub
      (hf.aestronglyMeasurable hh.measurableSet)).norm.aemeasurable.pow_const
        2).aestronglyMeasurable
  obtain ⟨ha, hl⟩ := hd e he
  obtain ⟨hj, hk⟩ := transfer_bound ha hm (fun _ => sq_nonneg _)
    ((ae_restrict_mem hh.measurableSet).mono (hb e))
  exact ⟨ha, hl.trans (min_le_left _ _), hj, hk.trans ((mul_comm _ _).trans_le
    ((le_div_iff₀ hc).mp (hl.trans (min_le_right _ _))))⟩

open private graphError graph_cont graph_nonneg graph_diff apply_sub from
  RicciFlow.Geometry.Flow.RicciFlow.NativeInwardJet

private lemma inside_patch {K O : Set Space} (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O)
    {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ) {f : Space → ℝ} (hf : tsupport f ⊆ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo (0 : ℝ) δ,
      HasCompactSupport (nativeTangentMean φ e f) ∧ tsupport (nativeTangentMean φ e f) ⊆ O := by
  obtain ⟨A, ha, hak, hao⟩ := exists_compact_between hk ho hs
  obtain ⟨δ, hδ, hb⟩ := hk.exists_cthickening_subset_open isOpen_interior hak
  refine ⟨δ, hδ, fun e he => ?_⟩
  have hl : tsupport (nativeTangentMean φ e f) ⊆ A := by
    refine closure_minimal ?_ ha.isClosed
    intro z hz
    by_contra h
    have hzero (y : Tang) : φ y • f (z + (0, e • y)) = 0 := by
      by_cases hy : φ y = 0
      · rw [hy, zero_smul]
      have hy' : ‖y‖ ≤ 1 := by simpa using hφ.2.1 (subset_tsupport φ hy)
      suffices f (z + (0, e • y)) = 0 by rw [this, smul_zero]
      by_contra hne
      apply h
      apply interior_subset
      apply hb
      apply Metric.mem_cthickening_of_dist_le z _ δ K (hf (subset_tsupport f hne))
      rw [dist_self_add_right, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
        norm_smul, Real.norm_eq_abs, abs_of_pos he.1]
      exact (mul_le_of_le_one_right he.1.le hy').trans he.2.le
    apply hz
    simp only [nativeTangentMean, hzero, integral_zero]
  exact ⟨ha.of_isClosed_subset (isClosed_tsupport _) hl, hl.trans hao⟩

private lemma apply_cont (L : NativeInwardOperator n) {f : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f Half) : ContinuousOn (nativeInwardApply L f) Half := by
  let _ := L.enumI
  let _ := L.enumJ
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Half := hf.fderiv_of_isOpen hh (by simp)
  have hd' := hd.continuousOn_fderiv_of_isOpen hh (by simp)
  have h₁ (v : Space) : ContinuousOn (fun z => fderiv ℝ f z v) Half :=
    hd.continuousOn.clm_apply continuousOn_const
  have h₂ (v w : Space) : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ f) z v w) Half :=
    (hd'.clm_apply continuousOn_const).clm_apply continuousOn_const
  unfold nativeInwardApply
  apply ContinuousOn.add
  · apply ContinuousOn.add (h₂ _ _)
    exact continuousOn_finsetSum _ fun i _ =>
      (L.smoothA i).continuous.continuousOn.mul (h₂ _ _)
  · exact continuousOn_finsetSum _ fun j _ =>
      (L.smoothB j).continuous.continuousOn.mul (h₁ _)

private lemma integrable_components (L : NativeInwardOperator n) {f : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f Half) (hi : Integrable (graphError L f) Vol) :
    Integrable (fun z => ‖f z‖ ^ 2) Vol ∧ Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) Vol ∧
    Integrable (fun z => ‖nativeInwardApply L f z‖ ^ 2) Vol := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have part {Y : Type} [NormedAddCommGroup Y] {g : Space → Y} (hc : ContinuousOn g Half)
      (hl : ∀ z, ‖g z‖ ^ 2 ≤ graphError L f z) : Integrable (fun z => ‖g z‖ ^ 2) Vol :=
    hi.mono' ((hc.norm.pow 2).aestronglyMeasurable hh.measurableSet) (by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hl z)
  refine ⟨part hf.continuousOn ?_, part (hf.continuousOn_fderiv_of_isOpen hh (by simp)) ?_,
    part (apply_cont L hf) ?_⟩
  · intro z
    rw [Real.norm_eq_abs, sq_abs]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · exact fun _ => le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  · intro z
    rw [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma integrable_mean (L : NativeInwardOperator n) {f u : Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f Half) (hu : ContDiffOn ℝ ∞ u Half)
    (hi : Integrable (graphError L f) Vol) (hj : Integrable (graphError L (u - f)) Vol) :
    Integrable (graphError L u) Vol := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  apply ((hj.add hi).const_mul (2 : ℝ)).mono'
    ((graph_cont L hu).aestronglyMeasurable hh.measurableSet)
  filter_upwards [ae_restrict_mem hh.measurableSet] with z hz
  have hc : ContDiffAt ℝ ∞ (0 : Space → ℝ) z := contDiffAt_const
  have hb := graph_diff L (hu.contDiffAt (hh.mem_nhds hz)) (hf.contDiffAt (hh.mem_nhds hz)) hc
  rw [sub_zero, sub_zero] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (graph_nonneg _ _ _)]
  exact hb

private lemma graph_estimate (L : NativeInwardOperator n) {φ : Tang → ℝ}
    (hφ : nativeTangentialKernel φ) (e : ℝ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {C r : ℝ} {m : Space → ℝ}
    (hc : 0 < C) (hb : ∀ z ∈ Half,
      (nativeInwardApply L (nativeTangentMean φ e f) z -
        nativeTangentMean φ e (nativeInwardApply L f) z) ^ 2 ≤
      C * m z)
    {a b c : Space → ℝ}
    (ha : a = fun z => ‖nativeTangentMean φ e f z - f z‖ ^ 2)
    (hd : b = fun z => ‖nativeTangentMean φ e (fderiv ℝ f) z - fderiv ℝ f z‖ ^ 2)
    (hp : c = fun z => ‖nativeTangentMean φ e (nativeInwardApply L f) z -
      nativeInwardApply L f z‖ ^ 2)
    (ia : Integrable a Vol) (ib : Integrable b Vol) (ic : Integrable c Vol)
    (io : Integrable m Vol)
    (ba : (∫ z, a z ∂Vol) ≤ r) (bb : (∫ z, b z ∂Vol) ≤ r) (bc : (∫ z, c z ∂Vol) ≤ r)
    (bo : (∫ z, m z ∂Vol) ≤ r) :
    let u := nativeTangentMean φ e f
    Integrable (graphError L (u - f)) Vol ∧ (∫ z, graphError L (u - f) z ∂Vol) ≤
      (4 + 2 * C) * r := by
  intro u
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hu : ContDiffOn ℝ ∞ u Half := mean_smooth hφ hf e
  let B := fun z => a z + b z + 2 * (C * m z + c z)
  have hi : Integrable B Vol := (ia.add ib).add (((io.const_mul C).add ic).const_mul 2)
  have hle : ∀ᵐ z ∂Vol, graphError L (u - f) z ≤ B z := by
    filter_upwards [ae_restrict_mem hh.measurableSet] with z hz
    have hv := hu.contDiffAt (hh.mem_nhds hz)
    have hw := hf.contDiffAt (hh.mem_nhds hz)
    have hx : fderiv ℝ u z = nativeTangentMean φ e (fderiv ℝ f) z :=
      mean_derivative hφ hf e z hz
    rw [graphError, Pi.sub_apply, apply_sub L hv hw, fderiv_sub (hv.differentiableAt (by simp))
      (hw.differentiableAt (by simp)), hx]
    unfold B
    simp only [ha, hd, hp, Real.norm_eq_abs, sq_abs]
    apply add_le_add (le_refl _)
    have ht (x y z : ℝ) : (x - z) ^ 2 ≤ 2 * ((x - y) ^ 2 + (y - z) ^ 2) := by
      nlinarith only [sq_nonneg (x - 2 * y + z)]
    refine (ht _ (nativeTangentMean φ e (nativeInwardApply L f) z) _).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hb z hz) le_rfl) (by norm_num)
  have hg := hi.mono' ((graph_cont L (hu.sub hf)).aestronglyMeasurable hh.measurableSet) (by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (graph_nonneg _ _ _)]
    exact hz)
  refine ⟨hg, (integral_mono_ae hg hi hle).trans ?_⟩
  have he : (∫ z, B z ∂Vol) = (∫ z, a z ∂Vol) + (∫ z, b z ∂Vol) +
      2 * (C * (∫ z, m z ∂Vol) + ∫ z, c z ∂Vol) := by
    have h := integral_add (ia.add ib) (((io.const_mul C).add ic).const_mul 2)
    simp only [Pi.add_apply, integral_add ia ib, integral_const_mul,
      integral_add (io.const_mul C) ic] at h
    exact h
  rw [he]
  linarith only [ba, bb, bc, mul_le_mul_of_nonneg_left bo hc.le]

private lemma assemble_mean (n : ℕ) (hc : nativeTangentCommutator n)
    (hr : nativeTangentRegularity n) : nativeInwardRegularization n := by
  unfold nativeInwardRegularization
  intro X H L ν T G O K ho hk hs f hK hf _ hi ht ε hε
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  obtain ⟨φ, hφ⟩ := native_tangential_kernel n
  obtain ⟨C, hp, hb⟩ := hc φ hφ L K hk
  obtain ⟨ia, ib, ic⟩ := integrable_components L hf hi
  let r := ε / (4 + 2 * C)
  have hp' : 0 < 4 + 2 * C := by positivity
  have hpos : 0 < r := div_pos hε hp'
  let D := fun z => ‖fderiv ℝ f z‖ ^ 2
  let I := ∫ z, D z ∂ν
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hI' : 0 < I + 1 := by positivity
  obtain ⟨a, ha, h₀⟩ := (native_tangent_mean n φ hφ f hf.continuousOn).2 ia r hpos
  obtain ⟨b, hb', h₁⟩ := (native_tangent_mean n φ hφ (fderiv ℝ f)
    (hf.continuousOn_fderiv_of_isOpen hh (by simp))).2 ib _ (half_pos hpos)
  obtain ⟨c, hc', h₂⟩ := (native_tangent_mean n φ hφ (nativeInwardApply L f)
    (apply_cont L hf)).2 ic r hpos
  obtain ⟨d, hd, h₃⟩ := inside_patch hk ho hs hφ hK
  obtain ⟨e, he, he'⟩ := exists_between (lt_min zero_lt_one (lt_min ha (lt_min hb'
    (lt_min hc' (lt_min hd (div_pos (half_pos hpos) hI'))))))
  simp only [lt_min_iff] at he'
  obtain ⟨he₁, hea, heb, hec, hed, hei⟩ := he'
  obtain ⟨_, _, i₀, b₀⟩ := h₀ e ⟨he, hea⟩
  obtain ⟨io, bo, i₁, b₁⟩ := h₁ e ⟨he, heb⟩
  obtain ⟨_, _, i₂, b₂⟩ := h₂ e ⟨he, hec⟩
  obtain ⟨huk, huo⟩ := h₃ e ⟨he, hed⟩
  let m := fun z => nativeTangentOsc e (fderiv ℝ f) z + e ^ 2 * D z
  have im : Integrable m ν := io.add (ib.const_mul _)
  have bm : (∫ z, m z ∂ν) ≤ r := by
    unfold m D
    rw [integral_add io (ib.const_mul (e ^ 2)), integral_const_mul]
    have hs' : e ^ 2 * I ≤ r / 2 := calc
      _ ≤ e * (I + 1) := mul_le_mul (by nlinarith only [he, he₁]) (by linarith) hI he.le
      _ ≤ _ := ((lt_div_iff₀ hI').mp hei).le
    exact (add_le_add bo hs').trans_eq (add_halves r)
  let u := nativeTangentMean φ e f
  have hu : ContDiffOn ℝ ∞ u H := mean_smooth hφ hf e
  obtain ⟨hgi, hge⟩ := graph_estimate L hφ e hf (m := m) hp (hb f hK hf e ⟨he, he₁⟩)
    rfl rfl rfl i₀ i₁ i₂ im b₀ (b₁.trans (half_le_self hpos.le)) b₂ bm
  have hgu := integrable_mean L hf hu hi hgi
  obtain ⟨hju, hsu⟩ := hr φ hφ L f (hk.of_isClosed_subset (isClosed_tsupport _) hK)
    hf ib ht e ⟨he, he₁⟩ hgu
  exact ⟨u, hu, huk, huo, hju, hsu, hgi, hge.trans_eq (mul_div_cancel₀ ε hp'.ne')⟩

/-- Use one scale meeting the support and all three strong convergence
requirements, including the drift contribution to the commutator. -/
theorem native_tangent_assembly (n : ℕ) : nativeTangentAssemblyContract n :=
  assemble_mean n

end DifferentialGeometry.PDE.RicciFlow
end
