/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTangentCommutator

/-! # Fixed-scale derivatives in the normalized inward chart -/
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

/-- The slice bound uses only the value on the same positive height.
The constant can depend on the smoothing scale. -/
def nativeTangentSliceContract (n : ℕ) : Prop :=
  let Y := EuclideanSpace ℝ (Fin n)
  let X := ℝ × Y
  let H := {z : X | 0 < z.1}
  ∀ φ : Y → ℝ, nativeTangentialKernel φ → ∀ e : ℝ, 0 < e →
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℝ, ContDiffOn ℝ ∞ f H →
      ∀ d : ℝ, 0 < d → Integrable (fun x => f (d, x) ^ 2) →
        let v := fun x => nativeTangentMean φ e f (d, x)
        Integrable (nativeJetSquare v) ∧
        (∫ x, nativeJetSquare v x) ≤ C * ∫ x, f (d, x) ^ 2

/-- The operator already controls the pure normal term once the mixed
derivatives of the same average are in L². -/
def nativeTangentJetContract (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, nativeTangentialKernel φ →
    ∀ (L : NativeInwardOperator n) (f : X → ℝ), HasCompactSupport f → ContDiffOn ℝ ∞ f H →
    Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) ν → ∀ e ∈ Ioo (0 : ℝ) 1,
      let u := nativeTangentMean φ e f
      Integrable (fun z => u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2 + nativeInwardApply L u z ^ 2) ν →
      Integrable (nativeJetSquare u) ν

/-- Tangential regularization without auxiliary chart estimates. -/
def nativeTangentDensityContract (n : ℕ) : Prop :=
  nativeInwardRegularization n ∧ nativeSlicedGraphDensity n

variable {n : ℕ}
local notation "Tang" => EuclideanSpace ℝ (Fin n)
local notation "Space" => ℝ × Tang
local notation "Half" => (Set.ofPred fun z : Space => 0 < Prod.fst z)
local notation "Vol" => (Measure.restrict volume Half)
local notation "BallY" => (Metric.closedBall (0 : Tang) 1)

open private shift_mem mean_derivative mean_smooth kernel_bound fiber_estimate shift_cont
  integrable_components from RicciFlow.Geometry.Flow.RicciFlow.NativeTangentAverage
open private half_open shifted_cont mean_apply dd_mean diff_eval compact_bound shift_size
  from RicciFlow.Geometry.Flow.RicciFlow.NativeTangentCommutator
open private jet_cont jet_nonneg coeffSize graphError from
  RicciFlow.Geometry.Flow.RicciFlow.NativeInwardJet
open private split_second from RicciFlow.Geometry.Flow.RicciFlow.NativeInwardNormal
open private transfer_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity

private def rootMass {Y : Type} [NormedAddCommGroup Y] (g : Tang → Y) : ℝ :=
  Real.sqrt ((volume.real BallY + 1) * ∫ y in BallY, ‖g y‖ ^ 2)

private lemma mass_sq {Y : Type} [NormedAddCommGroup Y] (g : Tang → Y) :
    rootMass g ^ 2 = (volume.real BallY + 1) * ∫ y in BallY, ‖g y‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (add_nonneg measureReal_nonneg zero_le_one)
    (integral_nonneg fun _ => sq_nonneg _))

private lemma mass_bound {Y : Type} [NormedAddCommGroup Y] {g : Tang → Y}
    (hc : Continuous g) {u : Tang → ℝ} (hs : ∀ y ∉ BallY, u y = 0)
    {B : ℝ} (hp : 0 ≤ B) (hb : ∀ y ∈ BallY, ‖u y‖ ≤ B * ‖g y‖) :
    ‖∫ y, u y‖ ≤ B * rootMass g := by
  have hn : 0 ≤ rootMass g := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hp hn)
  rw [mul_pow, mass_sq, ← mul_assoc]
  exact kernel_bound hc.norm hs hb

private lemma shifted_square {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    (hi : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) Vol) (e : ℝ) :
    Integrable (fun z => rootMass (fun y : Tang => fderiv ℝ f (z + (0, e • y))) ^ 2)
      Vol := by
  let g := fun p : Space × Tang => ‖fderiv ℝ f (p.1 + (0, e • p.2))‖ ^ 2
  have hg : ContinuousOn g (Half ×ˢ BallY) :=
    (shift_cont (hf.continuousOn_fderiv_of_isOpen half_open (by simp)) e).norm.pow 2
  have hm := hg.aestronglyMeasurable (μ := volume)
    (half_open.measurableSet.prod measurableSet_closedBall)
  let D := fun z => ‖fderiv ℝ f z‖ ^ 2
  have ha (y : Tang) (_ : y ∈ BallY) :
      Integrable (fun x => g (x, y)) Vol ∧ (∫ x, g (x, y) ∂Vol) ≤ ∫ x, D x ∂Vol := by
    let a : Space := (0, e • y)
    let : (volume : Measure Space).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hp := (measurePreserving_add_right volume a).restrict_preimage
      (half_open (n := n)).measurableSet
    have he : (fun x => x + a) ⁻¹' Half = Half := by
      ext x
      change 0 < x.1 + 0 ↔ 0 < x.1
      rw [add_zero]
    rw [he] at hp
    exact ⟨hp.integrable_comp_of_integrable hi,
      (hp.integral_comp (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding D).le⟩
  have h := (fiber_estimate measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne hm (fun _ => sq_nonneg _) ha).1
  simp only [mass_sq]
  exact h.const_mul _

private lemma slice_mass {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) (e : ℝ)
    {d : ℝ} (hd : 0 < d) (hi : Integrable (fun x => f (d, x) ^ 2)) :
    let m := fun x => rootMass (fun y : Tang => f (d, x + e • y)) ^ 2
    Integrable m ∧ (∫ x, m x) ≤
      ((volume.real BallY + 1) * volume.real BallY) * ∫ x, f (d, x) ^ 2 := by
  intro m
  let g := fun p : Tang × Tang => f (d, p.1 + e • p.2) ^ 2
  have hg : Continuous g :=
    (hf.continuousOn.comp_continuous (f := fun p : Tang × Tang => (d, p.1 + e • p.2))
      (by fun_prop) (fun _ => hd)).pow 2
  have ha (y : Tang) (_ : y ∈ BallY) :
      Integrable (fun x => g (x, y)) (volume.restrict univ) ∧
      (∫ x in univ, g (x, y)) ≤ ∫ x, f (d, x) ^ 2 := by
    let a := e • y
    have hp := measurePreserving_add_right volume a
    rw [Measure.restrict_univ]
    exact ⟨hp.integrable_comp_of_integrable hi, (hp.integral_comp
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
      (fun x => f (d, x) ^ 2)).le⟩
  obtain ⟨i, b⟩ := fiber_estimate measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne hg.aestronglyMeasurable
    (fun _ => sq_nonneg _) ha
  rw [Measure.restrict_univ] at i
  rw [setIntegral_univ] at b
  simp only [m, mass_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left b (add_nonneg measureReal_nonneg zero_le_one)

private lemma kernel_off {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {y : Tang} (hy : y ∉ BallY) :
    φ y = 0 ∧ fderiv ℝ φ y = 0 ∧ fderiv ℝ (fderiv ℝ φ) y = 0 := by
  have h : y ∉ tsupport φ := fun h => hy (hφ.2.1 h)
  have h' : y ∉ tsupport (fderiv ℝ φ) := fun h' => h (tsupport_fderiv_subset ℝ h')
  exact ⟨image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h',
    image_eq_zero_of_notMem_tsupport fun a => h' (tsupport_fderiv_subset ℝ a)⟩

private lemma first_eq {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {z : Space} (hz : z ∈ Half)
    {e : ℝ} (he : 0 < e) (v : Tang) :
    fderiv ℝ (nativeTangentMean φ e f) z (0, v) =
      -(∫ y, fderiv ℝ φ y v * f (z + (0, e • y))) / e := by
  have hk : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hφ.2.1
  rw [mean_derivative hφ hf e z hz,
    mean_apply hφ (hf.continuousOn_fderiv_of_isOpen half_open (by simp)) hz]
  exact native_tangent_transfer n φ hφ.1 hk f hf e he z hz v

private lemma mixed_eq {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {z : Space} (hz : z ∈ Half)
    {e : ℝ} (he : 0 < e) (v : Tang) (w : Space) :
    fderiv ℝ (fderiv ℝ (nativeTangentMean φ e f)) z (0, v) w =
      -(∫ y, fderiv ℝ φ y v * fderiv ℝ f (z + (0, e • y)) w) / e := by
  have hk : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hφ.2.1
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Half := hf.fderiv_of_isOpen half_open (by simp)
  have hw : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x w) Half := hd.clm_apply contDiffOn_const
  rw [dd_mean hφ hf hz]
  refine Eq.trans ?_ (native_tangent_transfer n φ hφ.1 hk _ hw e he z hz v)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [smul_eq_mul]
  rw [diff_eval hf (shift_mem hz e y)]

private lemma tangential_eq {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {z : Space} (hz : z ∈ Half)
    {e : ℝ} (he : 0 < e) (v w : Tang) :
    fderiv ℝ (fderiv ℝ (nativeTangentMean φ e f)) z (0, v) (0, w) =
      (∫ y, fderiv ℝ (fderiv ℝ φ) y w v * f (z + (0, e • y))) / e ^ 2 := by
  have hk : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hφ.2.1
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have hψ : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) := hd.clm_apply contDiff_const
  have ht := native_tangent_transfer n _ hψ (hk.fderiv_apply ℝ v) f hf e he z hz w
  have h (y : Tang) :
      fderiv ℝ (fun x => fderiv ℝ φ x v) y w = fderiv ℝ (fderiv ℝ φ) y w v :=
    congrArg (fun l : Tang →L[ℝ] ℝ => l w)
      (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
        (hd.differentiable (by simp) y).hasFDerivAt).fderiv)
  simp only [h] at ht
  rw [mixed_eq hφ hf hz he, ht]
  simp only [neg_div, neg_neg, div_div, sq]

private lemma slice_diff {u : Space → ℝ} (hu : ContDiffOn ℝ ∞ u Half)
    {d : ℝ} (hd : 0 < d) (x v : Tang) :
    fderiv ℝ (fun y => u (d, y)) x v = fderiv ℝ u (d, x) (0, v) := by
  have hm : (d, x) ∈ Half := hd
  have h := (hu.differentiableOn (by simp)).differentiableAt (half_open.mem_nhds hm)
  exact congrArg (fun l : Tang →L[ℝ] ℝ => l v) (h.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) d x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv

private lemma slice_smooth {u : Space → ℝ} (hu : ContDiffOn ℝ ∞ u Half)
    {d : ℝ} (hd : 0 < d) : ContDiff ℝ ∞ (fun y => u (d, y)) := by
  rw [← contDiffOn_univ]
  exact hu.comp (f := fun y => (d, y)) (by fun_prop) fun _ _ => hd

private lemma slice_second {u : Space → ℝ} (hu : ContDiffOn ℝ ∞ u Half)
    {d : ℝ} (hd : 0 < d) (x v w : Tang) :
    fderiv ℝ (fderiv ℝ (fun y => u (d, y))) x v w =
      fderiv ℝ (fderiv ℝ u) (d, x) (0, v) (0, w) := by
  let U := fun y => u (d, y)
  have he : (fun y => fderiv ℝ U y w) = fun y => fderiv ℝ u (d, y) (0, w) :=
    funext fun y => slice_diff hu hd y w
  have hs : ContDiff ℝ ∞ (fderiv ℝ U) := (slice_smooth hu hd).fderiv_right (by simp)
  have h : fderiv ℝ (fun y => fderiv ℝ U y w) x v = fderiv ℝ (fderiv ℝ U) x v w :=
    congrArg (fun l : Tang →L[ℝ] ℝ => l v)
      (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
        (hs.differentiable (by simp) x).hasFDerivAt).fderiv)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ u) Half := hu.fderiv_of_isOpen half_open (by simp)
  have hw : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z (0, w)) Half :=
    hD.clm_apply contDiffOn_const
  rw [he, slice_diff hw hd x v, diff_eval hu (show (d, x) ∈ Half from hd)] at h
  exact h.symm

private lemma kernel_bounds {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ BallY,
      ‖φ y‖ ≤ C ∧ (∀ v, ‖fderiv ℝ φ y v‖ ≤ C * ‖v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ φ) y v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  have hk : IsCompact BallY := isCompact_closedBall _ _
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  obtain ⟨A, ha, hA⟩ := compact_bound hk hφ.1.continuous
  obtain ⟨B, hb, hB⟩ := compact_bound hk hd.continuous
  obtain ⟨C, hc, hC⟩ := compact_bound hk (hd.continuous_fderiv (by simp))
  refine ⟨A + B + C, by positivity, fun y hy => ⟨(hA y hy).trans (by linarith), ?_, ?_⟩⟩
  · intro v
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hB y hy).trans (by linarith)) (norm_nonneg _))
  · intro v w
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC y hy).trans (by linarith)) (norm_nonneg _))

private lemma slice_point {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {d : ℝ} (hd : 0 < d)
    {e : ℝ} (he : 0 < e) (x : Tang) {C : ℝ} (hp : 0 ≤ C)
    (hc : ∀ y ∈ BallY,
      ‖φ y‖ ≤ C ∧ (∀ v, ‖fderiv ℝ φ y v‖ ≤ C * ‖v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ φ) y v w‖ ≤ C * ‖v‖ * ‖w‖) :
    nativeJetSquare (fun y => nativeTangentMean φ e f (d, y)) x ≤
      (C ^ 2 + (C / e) ^ 2 + (C / e ^ 2) ^ 2) *
        rootMass (fun y : Tang => f (d, x + e • y)) ^ 2 := by
  let u := nativeTangentMean φ e f
  let U := fun y => u (d, y)
  let z := (d, x)
  have hz : z ∈ Half := hd
  let g := fun y : Tang => f (z + (0, e • y))
  let m := rootMass g
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hg : Continuous g := shifted_cont hf.continuousOn hz e
  have hs := mean_smooth hφ hf e
  have h₀ : ‖U x‖ ≤ C * m := by
    apply mass_bound hg _ hp
    · intro y hy
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hc y hy).1 (norm_nonneg _)
    · intro y hy
      rw [(kernel_off hφ hy).1, zero_smul]
  have h₁ : ‖fderiv ℝ U x‖ ≤ C / e * m := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [slice_diff hs hd, first_eq hφ hf hz he, norm_div, norm_neg,
      Real.norm_of_nonneg he.le]
    refine (div_le_div_of_nonneg_right (mass_bound hg ?_ (mul_nonneg hp
      (norm_nonneg v)) ?_) he.le).trans_eq (by unfold m; ring)
    · intro y hy
      rw [(kernel_off hφ hy).2.1, zero_apply, zero_mul]
    · intro y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hc y hy).2.1 v) (norm_nonneg _)
  have h₂ : ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ C / e ^ 2 * m := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [slice_second hs hd, tangential_eq hφ hf hz he, norm_div, Real.norm_of_nonneg
      (sq_nonneg _)]
    refine (div_le_div_of_nonneg_right (mass_bound hg ?_ (B := C * ‖w‖ * ‖v‖)
      (by positivity) ?_) (sq_nonneg e)).trans_eq (by unfold m; ring)
    · intro y hy
      rw [(kernel_off hφ hy).2.2, zero_apply, zero_apply, zero_mul]
    · intro y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hc y hy).2.2 w v) (norm_nonneg _)
  have h := add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← add_mul] at h
  have hm' : m = rootMass (fun y : Tang => f (d, x + e • y)) := by
    unfold m g z
    simp
  rw [hm'] at h
  exact h

/-- Tangential derivatives of the slice cost only powers of the fixed
smoothing scale. No constant depends on the height. -/
theorem native_tangent_slice (n : ℕ) : nativeTangentSliceContract n := by
  unfold nativeTangentSliceContract
  intro Y X H φ hφ e he
  obtain ⟨C, hp, hc⟩ := kernel_bounds hφ
  let Q := C ^ 2 + (C / e) ^ 2 + (C / e ^ 2) ^ 2
  let V := volume.real (Metric.closedBall (0 : Y) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  have hq : 0 ≤ Q := by unfold Q; positivity
  refine ⟨Q * ((V + 1) * V) + 1, by positivity, fun f hf d hd hi => ?_⟩
  intro v
  have hs : ContDiff ℝ ∞ v := slice_smooth (mean_smooth hφ hf e) hd
  have hm : Continuous (nativeJetSquare v) :=
    continuousOn_univ.mp (jet_cont isOpen_univ hs.contDiffOn)
  obtain ⟨i, b⟩ := slice_mass hf e hd hi
  obtain ⟨j, c⟩ := transfer_bound i hm.aestronglyMeasurable (jet_nonneg v)
    (C := Q) (ae_of_all _ fun x => slice_point hφ hf hd he x hp hc)
  refine ⟨j, c.trans ((mul_le_mul_of_nonneg_left b hq).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (integral_nonneg fun _ => sq_nonneg _)

private lemma mixed_control {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {e : ℝ} (he : 0 < e) {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    (hi : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) Vol) :
    let u := nativeTangentMean φ e f
    ∃ P : Space → ℝ, Integrable (fun z => P z ^ 2) Vol ∧ ∀ z ∈ Half,
      ∀ (v : Tang) (w : Space),
        ‖fderiv ℝ (fderiv ℝ u) z (0, v) w‖ ≤ P z * ‖v‖ * ‖w‖ := by
  intro u
  obtain ⟨C, hp, hc⟩ := kernel_bounds hφ
  let G := fun (z : Space) (y : Tang) => fderiv ℝ f (z + (0, e • y))
  refine ⟨fun z => C / e * rootMass (G z), ?_, fun z hz v w => ?_⟩
  · simp only [mul_pow]
    exact (shifted_square hf hi e).const_mul _
  have hg : Continuous (G z) :=
    shifted_cont (hf.continuousOn_fderiv_of_isOpen half_open (by simp)) hz e
  unfold u
  rw [mixed_eq hφ hf hz he, norm_div, norm_neg, Real.norm_of_nonneg he.le]
  refine (div_le_div_of_nonneg_right (mass_bound hg ?_ (B := C * ‖v‖ * ‖w‖)
    (by positivity) ?_) he.le).trans_eq (by ring)
  · intro y hy
    rw [(kernel_off hφ hy).2.1, zero_apply, zero_mul]
  · intro y hy
    rw [norm_mul]
    exact (mul_le_mul ((hc y hy).2.1 v) ((G z y).le_opNorm w)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma mean_compact {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : HasCompactSupport f) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    HasCompactSupport (nativeTangentMean φ e f) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hf.isBounded
  refine (isCompact_closedBall (0 : Space) (r + 1)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
  intro z hz
  by_contra h
  have hzero (y : Tang) : φ y • f (z + (0, e • y)) = 0 := by
    by_cases hy : φ y = 0
    · rw [hy, zero_smul]
    suffices f (z + (0, e • y)) = 0 by rw [this, smul_zero]
    by_contra hn
    have hd := (shift_size z he.1.le (hφ.2.1 (subset_tsupport φ hy))).trans he.2.le
    rw [← dist_eq_norm] at hd
    exact h (Metric.mem_closedBall.mpr ((dist_triangle z _ 0).trans
      ((add_le_add hd (Metric.mem_closedBall.mp (hr (subset_tsupport f hn)))).trans_eq
        (add_comm _ _))))
  exact hz (by simp only [nativeTangentMean, hzero, integral_zero])

private lemma coeff_bound (L : NativeInwardOperator n) {u : Space → ℝ}
    (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ tsupport u, coeffSize L z ≤ C := by
  let _ := L.enumI
  let _ := L.enumJ
  have hc : Continuous (coeffSize L) := by
    unfold coeffSize
    apply Continuous.add
    · apply Continuous.add continuous_const
      exact continuous_finsetSum _ fun i _ =>
        ((L.smoothA i).continuous.abs.mul continuous_const).mul continuous_const
    · exact continuous_finsetSum _ fun j _ => (L.smoothB j).continuous.abs.mul continuous_const
  obtain ⟨C, hp, hb⟩ := compact_bound hk hc
  exact ⟨C, hp, fun z hz => (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact hb z hz)⟩

private lemma recover_normal (L : NativeInwardOperator n) (u : Space → ℝ) (z : Space)
    {R : ℝ} (hg : ‖fderiv ℝ u z‖ ≤ R) (hl : ‖nativeInwardApply L u z‖ ≤ R)
    (hm : ∀ (v : Tang) (w : Space), ‖fderiv ℝ (fderiv ℝ u) z (0, v) w‖ ≤ R * ‖v‖ * ‖w‖) :
    ‖fderiv ℝ (fderiv ℝ u) z (1, 0) (1, 0)‖ ≤ coeffSize L z * R := by
  let _ := L.enumI
  let _ := L.enumJ
  let D := fderiv ℝ u z
  let E := fderiv ℝ (fderiv ℝ u) z
  let A := ∑ i, L.A i z * E (0, L.tangential i) (L.innerDir i)
  let B := ∑ j, L.B j z * D (L.driftDir j)
  have he : E (1, 0) (1, 0) = nativeInwardApply L u z - A - B := by
    change _ = E (1, 0) (1, 0) + A + B - A - B
    ring
  change ‖E (1, 0) (1, 0)‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  unfold coeffSize
  simp only [add_mul, one_mul, Finset.sum_mul]
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add hl ?_)) ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hm _ _) (abs_nonneg _)).trans_eq ?_
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    ring
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hd := (D.le_opNorm (L.driftDir j)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (by ring)

private lemma recover_full {u : Space → ℝ} {z : Space} (hu : ContDiffAt ℝ 2 u z)
    {C R : ℝ} (hp : 0 ≤ C) (hr : 0 ≤ R)
    (hn : ‖fderiv ℝ (fderiv ℝ u) z (1, 0) (1, 0)‖ ≤ C * R)
    (hm : ∀ (v : Tang) (w : Space), ‖fderiv ℝ (fderiv ℝ u) z (0, v) w‖ ≤ R * ‖v‖ * ‖w‖) :
    ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ (C + 2) * R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h₁ (p : Space) : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ (p : Space) : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have h₃ := hm w.2 (1, 0)
  simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at h₃
  rw [split_second u z hu v w]
  refine (norm_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_mul, norm_mul, norm_mul]
  have a := mul_le_mul (mul_le_mul (h₁ w) (h₁ v) (norm_nonneg _) (norm_nonneg _))
    hn (norm_nonneg _) (by positivity)
  have b := (hm v.2 w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h₂ v) hr) (norm_nonneg _))
  have c := mul_le_mul (h₁ v) (h₃.trans (mul_le_mul_of_nonneg_left (h₂ w) hr))
    (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add (add_le_add a b) c).trans_eq (by ring)

private lemma jet_control (L : NativeInwardOperator n) {u : Space → ℝ}
    (hu : ContDiffOn ℝ ∞ u Half) (hk : HasCompactSupport u)
    (hi : Integrable (graphError L u) Vol) {P : Space → ℝ}
    (hj : Integrable (fun z => P z ^ 2) Vol)
    (hm : ∀ z ∈ Half, ∀ (v : Tang) (w : Space),
      ‖fderiv ℝ (fderiv ℝ u) z (0, v) w‖ ≤ P z * ‖v‖ * ‖w‖) :
    Integrable (nativeJetSquare u) Vol := by
  obtain ⟨C, hp, hc⟩ := coeff_bound L hk
  let F := fun z => graphError L u z + P z ^ 2
  have hF : Integrable F Vol := hi.add hj
  refine (transfer_bound hF ((jet_cont half_open hu).aestronglyMeasurable
    half_open.measurableSet) (jet_nonneg u) (C := 1 + (C + 2) ^ 2) ?_).1
  filter_upwards [ae_restrict_mem half_open.measurableSet] with z hz
  have ht : u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2 ≤ F z :=
    (le_add_of_nonneg_right (sq_nonneg (nativeInwardApply L u z))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hf : 0 ≤ F z := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans ht
  let R := Real.sqrt (F z)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hg : ‖fderiv ℝ u z‖ ≤ R :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans ht)
  have hl : ‖nativeInwardApply L u z‖ ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hp' : P z ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left
    (by unfold graphError; positivity))
  have hm' (v : Tang) (w : Space) :
      ‖fderiv ℝ (fderiv ℝ u) z (0, v) w‖ ≤ R * ‖v‖ * ‖w‖ :=
    (hm z hz v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp' (norm_nonneg _)) (norm_nonneg _))
  have hn : ‖fderiv ℝ (fderiv ℝ u) z (1, 0) (1, 0)‖ ≤ C * R := by
    by_cases hs : z ∈ tsupport u
    · exact (recover_normal L u z hg hl hm').trans (mul_le_mul_of_nonneg_right (hc z hs) hr)
    · have h₂ := image_eq_zero_of_notMem_tsupport
        (fun h => hs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h)))
      rw [h₂, zero_apply, zero_apply, norm_zero]
      exact mul_nonneg hp hr
  have hd := recover_full ((hu.contDiffAt (half_open.mem_nhds hz)).of_le (by simp)) hp hr hn hm'
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [mul_pow, show R ^ 2 = F z from Real.sq_sqrt hf] at h₂
  rw [add_mul, one_mul]
  exact add_le_add ht h₂

/-- Recover all second derivatives from the graph and the tangential estimate. -/
theorem native_tangent_jet (n : ℕ) : nativeTangentJetContract n := by
  unfold nativeTangentJetContract
  intro X H ν φ hφ L f hk hf hi e he u hu
  obtain ⟨P, hj, hm⟩ := mixed_control hφ he.1 hf hi
  exact jet_control L (mean_smooth hφ hf e) (mean_compact hφ hk he) hu hj hm

/-- Choose the value slice after fixing the kernel and its scale. -/
theorem native_tangent_regularity (n : ℕ) : nativeTangentRegularity n := by
  unfold nativeTangentRegularity
  intro X H ν φ hφ L f hk hf hi ht e he u hu
  refine ⟨native_tangent_jet n φ hφ L f hk hf hi e he hu, ?_⟩
  obtain ⟨C, hp, hc⟩ := native_tangent_slice n φ hφ e he.1
  intro δ η hδ hη
  obtain ⟨d, hd, i, b⟩ := ht δ (η / C) hδ (div_pos hη hp)
  obtain ⟨j, c⟩ := hc f hf d hd.1 i
  exact ⟨d, hd, j, c.trans ((mul_le_mul_of_nonneg_left b hp.le).trans_eq
    (mul_div_cancel₀ η hp.ne'))⟩

/-- The normalized sliced graph density now holds in every chart dimension. -/
theorem native_tangent_density (n : ℕ) : nativeTangentDensityContract n := by
  have h := native_tangent_assembly n (native_tangent_commutator n) (native_tangent_regularity n)
  exact ⟨h, native_inward_jet n h⟩

end DifferentialGeometry.PDE.RicciFlow
end
