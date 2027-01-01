/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTangentAverage
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Tangential differentiation and the normalized commutator -/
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

/-- Transfer one tangential derivative to a compact smooth kernel at
positive scale. The height stays fixed. -/
def nativeTangentTransferContract (n : ℕ) : Prop :=
  let Y := EuclideanSpace ℝ (Fin n)
  let X := ℝ × Y
  let H := {z : X | 0 < z.1}
  ∀ ψ : Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ h : X → ℝ, ContDiffOn ℝ ∞ h H →
    ∀ e : ℝ, 0 < e → ∀ z ∈ H, ∀ v : Y,
      (∫ y, ψ y * fderiv ℝ h (z + (0, e • y)) (0, v)) =
        -(∫ y, fderiv ℝ ψ y v * h (z + (0, e • y))) / e

/-- The differentiated coefficient term has a positive sign for the
positive translation convention. Subtract a constant before the transfer. -/
def nativeTangentIntegrationContract (n : ℕ) : Prop :=
  let Y := EuclideanSpace ℝ (Fin n)
  let X := ℝ × Y
  let H := {z : X | 0 < z.1}
  ∀ φ : Y → ℝ, nativeTangentialKernel φ →
    ∀ a : X → ℝ, ContDiff ℝ ∞ a → ∀ h : X → ℝ, ContDiffOn ℝ ∞ h H →
    ∀ e : ℝ, 0 < e → ∀ z ∈ H, ∀ v : Y,
      let t := fun y : Y => z + (0, e • y)
      (∫ y, φ y * (a z - a (t y)) * fderiv ℝ h (t y) (0, v)) =
        ∫ y, (φ y * fderiv ℝ a (t y) (0, v) -
          fderiv ℝ φ y v * ((a z - a (t y)) / e)) * (h (t y) - h z)

variable {n : ℕ}
local notation "Tang" => EuclideanSpace ℝ (Fin n)
local notation "Space" => ℝ × Tang
local notation "Half" => (Set.ofPred fun z : Space => 0 < Prod.fst z)
local notation "BallY" => (Metric.closedBall (0 : Tang) 1)

open private shift_mem mean_derivative kernel_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeTangentAverage

private lemma shift_diff {h : Space → ℝ} {z : Space} (e : ℝ) (y v : Tang)
    (hd : DifferentiableAt ℝ h (z + (0, e • y))) :
    fderiv ℝ (fun x : Tang => h (z + (0, e • x))) y v =
      e * fderiv ℝ h (z + (0, e • y)) (0, v) := by
  have ht := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul e)).const_add z
  refine (congrArg (fun l : Tang →L[ℝ] ℝ => l v) (hd.hasFDerivAt.comp y ht).fderiv).trans ?_
  change fderiv ℝ h (z + (0, e • y)) (0, e • v) = _
  rw [show ((0, e • v) : Space) = e • (0, v) by simp, map_smul, smul_eq_mul]

private lemma compact_ibp {ψ g : Tang → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hg : ContDiff ℝ ∞ g) (v : Tang) :
    (∫ y, ψ y * fderiv ℝ g y v) = -(∫ y, fderiv ℝ ψ y v * g y) := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun y _ => hs.differentiable (by simp) y) (fun y _ => hg.differentiable (by simp) y)
  · exact (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport (hk.fderiv_apply ℝ v).mul_right
  · exact (hs.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hk.mul_right
  · exact (hs.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_right

/-- Integration is over the entire tangential space. -/
theorem native_tangent_transfer (n : ℕ) : nativeTangentTransferContract n := by
  unfold nativeTangentTransferContract
  intro Y X H ψ hs hk h hh e he z hz v
  have ho : IsOpen H := isOpen_lt continuous_const continuous_fst
  have hg : ContDiff ℝ ∞ (fun y : Y => h (z + (0, e • y))) := by
    rw [← contDiffOn_univ]
    exact hh.comp (f := fun y : Y => z + (0, e • y))
      (by fun_prop) fun y _ => shift_mem hz e y
  rw [eq_div_iff he.ne', ← compact_ibp hs hk hg v, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [shift_diff e y v ((hh.differentiableOn (by simp)).differentiableAt
    (ho.mem_nhds (shift_mem hz e y)))]
  ring

private lemma center_product {a : Space → ℝ} (ha : ContDiff ℝ ∞ a)
    {φ : Tang → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space) (e : ℝ) (y v : Tang) :
    let t := fun x : Tang => z + (0, e • x)
    fderiv ℝ (fun x => φ x * (a z - a (t x))) y v =
      (a z - a (t y)) * fderiv ℝ φ y v - φ y * (e * fderiv ℝ a (t y) (0, v)) := by
  intro t
  have da := ha.differentiable (by simp)
  have hd : DifferentiableAt ℝ (fun x => a (t x)) y := by unfold t; fun_prop
  have h := ((hφ.differentiable (by simp) y).hasFDerivAt.mul
    (hd.hasFDerivAt.const_sub (a z))).fderiv
  change fderiv ℝ (φ * fun x => a z - a (t x)) y v = _
  rw [h, add_apply, smul_apply, smul_apply, neg_apply]
  unfold t
  rw [shift_diff e y v (da _), smul_eq_mul, smul_eq_mul]
  ring

/-- The centered factor eliminates the constant part of the inner derivative. -/
theorem native_tangent_integration (n : ℕ) : nativeTangentIntegrationContract n := by
  unfold nativeTangentIntegrationContract
  intro Y X H φ hφ a ha h hh e he z hz v t
  let ψ := fun y => φ y * (a z - a (t y))
  have hs : ContDiff ℝ ∞ ψ := by
    exact hφ.1.mul (contDiff_const.sub (ha.comp (by unfold t; fun_prop)))
  have hk : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hφ.2.1
  have ht := native_tangent_transfer n ψ hs hk.mul_right (fun x => h x - h z)
    (hh.sub contDiffOn_const) e he z hz v
  simp only [fderiv_sub_const] at ht
  rw [ht, ← integral_neg, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [ψ]
  rw [center_product ha hφ.1 z e y v]
  dsimp only [t]
  field_simp
  ring

private lemma half_open : IsOpen {z : Space | 0 < z.1} := isOpen_lt continuous_const continuous_fst

private lemma shifted_cont {Y : Type} [TopologicalSpace Y] {f : Space → Y}
    (hf : ContinuousOn f Half) {z : Space} (hz : z ∈ Half) (e : ℝ) :
    Continuous (fun y : Tang => f (z + (0, e • y))) :=
  hf.comp_continuous (f := fun y : Tang => z + (0, e • y)) (by fun_prop)
    (fun y => shift_mem hz e y)

private lemma phi_compact {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ) :
    HasCompactSupport φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hφ.2.1

private lemma mean_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {F : Space → Space →L[ℝ] Y} (hc : ContinuousOn F Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) (v : Space) :
    nativeTangentMean φ e F z v = nativeTangentMean φ e (fun x => F x v) z := by
  have hi : Integrable (fun y : Tang => φ y • F (z + (0, e • y))) :=
    (hφ.1.continuous.smul (shifted_cont hc hz e)).integrable_of_hasCompactSupport
      (phi_compact hφ).smul_right
  unfold nativeTangentMean
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

private lemma dd_mean {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) (v w : Space) :
    fderiv ℝ (fderiv ℝ (nativeTangentMean φ e f)) z v w =
      nativeTangentMean φ e (fun x => fderiv ℝ (fderiv ℝ f) x v w) z := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Half := hf.fderiv_of_isOpen half_open (by simp)
  have hc := hd.continuousOn_fderiv_of_isOpen half_open (by simp)
  have he : fderiv ℝ (nativeTangentMean φ e f) =ᶠ[𝓝 z]
      nativeTangentMean φ e (fderiv ℝ f) :=
    (half_open.eventually_mem hz).mono fun x hx => mean_derivative hφ hf e x hx
  rw [he.fderiv_eq, mean_derivative hφ hd e z hz, mean_apply hφ hc hz e v]
  exact mean_apply hφ (hc.clm_apply continuousOn_const) hz e w

private lemma diff_eval {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    {z : Space} (hz : z ∈ Half) (v w : Space) :
    fderiv ℝ (fun x => fderiv ℝ f x w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd := (hf.fderiv_of_isOpen half_open (m := ∞) (by simp)).differentiableOn (by simp)
  exact congrArg (fun l : Space →L[ℝ] ℝ => l v)
    (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
      (hd.differentiableAt (half_open.mem_nhds hz)).hasFDerivAt).fderiv)

private lemma weight_int {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {g : Space → ℝ} (hg : ContinuousOn g Half) {z : Space} (hz : z ∈ Half) (e : ℝ) :
    Integrable (fun y : Tang => φ y * g (z + (0, e • y))) :=
  (hφ.1.continuous.mul (shifted_cont hg hz e)).integrable_of_hasCompactSupport
    (phi_compact hφ).mul_right

private lemma mean_add {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {f g : Space → ℝ} (hf : ContinuousOn f Half) (hg : ContinuousOn g Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) :
    nativeTangentMean φ e (fun x => f x + g x) z =
      nativeTangentMean φ e f z + nativeTangentMean φ e g z := by
  simp only [nativeTangentMean, smul_eq_mul, mul_add]
  exact integral_add (weight_int hφ hf hz e) (weight_int hφ hg hz e)

private lemma mean_sum {ι : Type} [Fintype ι] {φ : Tang → ℝ}
    (hφ : nativeTangentialKernel φ) (g : ι → Space → ℝ) (hg : ∀ i, ContinuousOn (g i) Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) :
    nativeTangentMean φ e (fun x => ∑ i, g i x) z =
      ∑ i, nativeTangentMean φ e (g i) z := by
  simp only [nativeTangentMean, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => weight_int hφ (hg i) hz e

private def defect (φ : Tang → ℝ) (e : ℝ) (z : Space) (a g : Space → ℝ) : ℝ :=
  a z * nativeTangentMean φ e g z - nativeTangentMean φ e (fun x => a x * g x) z

private lemma defect_eq {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {a g : Space → ℝ} (ha : Continuous a) (hg : ContinuousOn g Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) :
    defect φ e z a g = ∫ y, φ y * (a z - a (z + (0, e • y))) * g (z + (0, e • y)) := by
  simp only [defect, nativeTangentMean, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub ((weight_int hφ hg hz e).const_mul _)
    (weight_int hφ (g := fun x => a x * g x) (ha.continuousOn.mul hg) hz e)]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; ring)

private def secondTerm (f : Space → ℝ) (v : Tang) (w : Space) (x : Space) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (0, v) w

private def firstTerm (f : Space → ℝ) (w : Space) (x : Space) : ℝ :=
  fderiv ℝ f x w

private lemma decompose (L : NativeInwardOperator n) {φ : Tang → ℝ}
    (hφ : nativeTangentialKernel φ) {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) :
    letI := L.enumI
    letI := L.enumJ
    nativeInwardApply L (nativeTangentMean φ e f) z -
        nativeTangentMean φ e (nativeInwardApply L f) z =
      (∑ i, defect φ e z (L.A i) (secondTerm f (L.tangential i) (L.innerDir i))) +
      ∑ j, defect φ e z (L.B j) (firstTerm f (L.driftDir j)) := by
  let _ := L.enumI
  let _ := L.enumJ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Half := hf.fderiv_of_isOpen half_open (by simp)
  have hc (v w : Space) : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ f) x v w) Half :=
    ((hd.continuousOn_fderiv_of_isOpen half_open (by simp)).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  let A := fun i x => L.A i x * secondTerm f (L.tangential i) (L.innerDir i) x
  let B := fun j x => L.B j x * firstTerm f (L.driftDir j) x
  have ha (i) : ContinuousOn (A i) Half :=
    (L.smoothA i).continuous.continuousOn.mul (hc _ _)
  have hb (j) : ContinuousOn (B j) Half :=
    (L.smoothB j).continuous.continuousOn.mul (hd.continuousOn.clm_apply continuousOn_const)
  have ha' : ContinuousOn (fun x => ∑ i, A i x) Half :=
    continuousOn_finsetSum _ fun i _ => ha i
  have hb' : ContinuousOn (fun x => ∑ j, B j x) Half :=
    continuousOn_finsetSum _ fun j _ => hb j
  have h := mean_add hφ ((hc (1, 0) (1, 0)).add ha') hb' hz e
  simp only [Pi.add_def] at h
  rw [mean_add hφ (hc _ _) ha' hz e, mean_sum hφ A ha hz, mean_sum hφ B hb hz] at h
  rw [show nativeTangentMean φ e (nativeInwardApply L f) z = _ from h]
  unfold secondTerm firstTerm
  simp only [nativeInwardApply, dd_mean hφ hf hz, mean_derivative hφ hf e z hz,
    mean_apply hφ hd.continuousOn hz, defect, Finset.sum_sub_distrib, A, B, firstTerm,
    secondTerm]
  ring

private lemma compact_bound {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W]
    {K : Set Y} (hk : IsCompact K) {a : Y → W} (ha : Continuous a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hk.bddAbove_image ha.norm.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun x hx =>
    (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

private lemma coefficient {K : Set Space} (hk : IsCompact K)
    {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z t : Space, ∀ e ∈ Ioo (0 : ℝ) 1, ‖z - t‖ ≤ e →
      z ∈ K ∨ t ∈ K → ‖a z - a t‖ ≤ C * e ∧ ‖fderiv ℝ a t‖ ≤ C := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hk.isBounded
  let B := Metric.closedBall (0 : Space) (r + 1)
  have hb : IsCompact B := isCompact_closedBall _ _
  obtain ⟨C, hp, hc⟩ := compact_bound hb (ha.continuous_fderiv (by simp))
  refine ⟨C, hp, fun z t e he hd h => ?_⟩
  have hi {x y : Space} (hx : x ∈ K) (hy : ‖x - y‖ ≤ e) : x ∈ B ∧ y ∈ B := by
    have hd' : dist y x ≤ 1 := by rw [dist_comm, dist_eq_norm]; exact hy.trans he.2.le
    have hx' := Metric.mem_closedBall.mp (hr hx)
    exact ⟨Metric.mem_closedBall.mpr (hx'.trans (le_add_of_nonneg_right zero_le_one)),
      Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans
        ((add_le_add hd' hx').trans_eq (add_comm _ _)))⟩
  obtain ⟨hz, ht⟩ : z ∈ B ∧ t ∈ B :=
    h.elim (fun h => hi h hd) (fun h => (hi h ((norm_sub_rev t z).trans_le hd)).symm)
  have hn := (convex_closedBall (0 : Space) (r + 1)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => ha.differentiable (by simp) x) hc ht hz
  exact ⟨hn.trans (mul_le_mul_of_nonneg_left hd hp), hc _ ht⟩

private lemma shift_size (z : Space) {e : ℝ} (he : 0 ≤ e) {y : Tang} (hy : y ∈ BallY) :
    ‖z - (z + (0, e • y))‖ ≤ e := by
  have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
  rw [← sub_sub, sub_self, zero_sub, norm_neg, Prod.norm_def, norm_zero, norm_smul,
    Real.norm_of_nonneg he]
  exact max_le he (mul_le_of_le_one_right he hy')

private def gauge (f : Space → ℝ) (e : ℝ) (z : Space) : ℝ :=
  ∫ y in BallY, ‖fderiv ℝ f (z + (0, e • y)) - fderiv ℝ f z‖ + e * ‖fderiv ℝ f z‖

private lemma gauge_bound {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    {z : Space} (hz : z ∈ Half) {e : ℝ}
    {g : Tang → ℝ} (hs : ∀ y ∉ BallY, g y = 0) {B : ℝ}
    (hb : ∀ y ∈ BallY, let t := z + (0, e • y)
      ‖g y‖ ≤ B * (‖fderiv ℝ f t - fderiv ℝ f z‖ + e * ‖fderiv ℝ f z‖)) :
    ‖∫ y, g y‖ ≤ B * gauge f e z := by
  have hc := shifted_cont (hf.continuousOn_fderiv_of_isOpen half_open (by simp)) hz e
  have hi := ((hc.sub (continuous_const (y := fderiv ℝ f z))).norm.add
    (continuous_const (y := e * ‖fderiv ℝ f z‖))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Tang) 1) (μ := volume)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, gauge, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul B)
    ((ae_restrict_mem measurableSet_closedBall).mono hb)

private lemma gauge_square {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half)
    {z : Space} (hz : z ∈ Half) (e : ℝ) :
    gauge f e z ^ 2 ≤ 2 * (volume.real BallY + 1) ^ 2 *
      (nativeTangentOsc e (fderiv ℝ f) z + e ^ 2 * ‖fderiv ℝ f z‖ ^ 2) := by
  let d := fun y : Tang => ‖fderiv ℝ f (z + (0, e • y)) - fderiv ℝ f z‖
  let b := e * ‖fderiv ℝ f z‖
  let V := volume.real BallY
  have hv : 0 ≤ V := measureReal_nonneg
  have hd : Continuous d := ((shifted_cont (hf.continuousOn_fderiv_of_isOpen
    half_open (by simp)) hz e).sub continuous_const).norm
  have hk : IsCompact BallY := isCompact_closedBall _ _
  have hi := hd.continuousOn.integrableOn_compact hk (μ := volume)
  have hj : IntegrableOn (fun _ : Tang => b) BallY volume :=
    integrableOn_const hk.measure_lt_top.ne
  have hl := kernel_bound (g := Set.indicator BallY d) hd
    (fun y hy => indicator_of_notMem hy _) (B := 1) (fun y hy => by
      rw [indicator_of_mem hy, one_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
  rw [integral_indicator hk.measurableSet, Real.norm_eq_abs, sq_abs, one_pow, one_mul] at hl
  let o := ∫ y in BallY, d y ^ 2
  have ho : 0 ≤ o := integral_nonneg fun y => sq_nonneg _
  have ho' : (∫ y in BallY, d y) ^ 2 ≤ (V + 1) ^ 2 * o :=
    hl.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hv, sq_nonneg V]) ho)
  have hb : (V * b) ^ 2 ≤ (V + 1) ^ 2 * b ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hv]) (sq_nonneg _)
  change (∫ y in BallY, d y + b) ^ 2 ≤ 2 * (V + 1) ^ 2 * (o + _)
  rw [integral_add hi hj, setIntegral_const, smul_eq_mul, ← mul_pow e]
  change ((∫ y in BallY, d y) + V * b) ^ 2 ≤ 2 * (V + 1) ^ 2 * (o + b ^ 2)
  nlinarith only [ho', hb, sq_nonneg ((∫ y in BallY, d y) - V * b)]

private lemma outside {K : Set Space} {f : Space → ℝ} (hs : tsupport f ⊆ K)
    {x : Space} (hx : x ∉ K) : fderiv ℝ f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hs (tsupport_fderiv_subset ℝ h))

private lemma drift_bound {K : Set Space} (hk : IsCompact K)
    {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) (w : Space) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Space → ℝ, tsupport f ⊆ K → ContDiffOn ℝ ∞ f Half →
      ∀ e ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Half,
        ‖defect φ e z a (firstTerm f w)‖ ≤ B * gauge f e z := by
  obtain ⟨C, hp, hc⟩ := coefficient hk ha
  obtain ⟨D, hd, hD⟩ := compact_bound (isCompact_closedBall (0 : Tang) 1) hφ.1.continuous
  refine ⟨D * C * ‖w‖, by positivity, fun f hs hf e he z hz => ?_⟩
  have hw : ContinuousOn (firstTerm f w) Half :=
    (hf.continuousOn_fderiv_of_isOpen half_open (by simp)).clm_apply continuousOn_const
  rw [defect_eq hφ ha.continuous hw hz]
  refine gauge_bound hf hz ?_ ?_
  · intro y hy
    have hy' : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.1 h)
    simp only [hy', zero_mul]
  intro y hy t
  have h₀ := he.1.le
  have h₁ : e * ‖fderiv ℝ f t‖ ≤
      ‖fderiv ℝ f t - fderiv ℝ f z‖ + e * ‖fderiv ℝ f z‖ := by
    have h := mul_le_mul_of_nonneg_left
      (norm_le_norm_sub_add (fderiv ℝ f t) (fderiv ℝ f z)) h₀
    rw [mul_add] at h
    exact h.trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) he.2.le) _)
  change ‖φ y * (a z - a t) * (fderiv ℝ f t w)‖ ≤ _
  by_cases ht : t ∈ K
  · have hb := (hc z t e he (shift_size z h₀ hy) (Or.inr ht)).1
    rw [norm_mul, norm_mul]
    calc
      _ ≤ D * (C * e) * (‖fderiv ℝ f t‖ * ‖w‖) :=
        mul_le_mul (mul_le_mul (hD y hy) hb (norm_nonneg _) hd)
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
      _ = D * C * ‖w‖ * (e * ‖fderiv ℝ f t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · rw [outside hs ht, zero_apply, mul_zero, norm_zero]
    positivity

private lemma mixed_eq {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) (v : Tang) (w : Space)
    {f : Space → ℝ} (hf : ContDiffOn ℝ ∞ f Half) {e : ℝ} (he : 0 < e)
    {z : Space} (hz : z ∈ Half) :
    defect φ e z a (secondTerm f v w) =
      ∫ y, (φ y * fderiv ℝ a (z + (0, e • y)) (0, v) -
        fderiv ℝ φ y v * ((a z - a (z + (0, e • y))) / e)) *
        ((fderiv ℝ f (z + (0, e • y)) - fderiv ℝ f z) w) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Half := hf.fderiv_of_isOpen half_open (by simp)
  have hw : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x w) Half := hd.clm_apply contDiffOn_const
  have hc : ContinuousOn (secondTerm f v w) Half :=
    ((hd.continuousOn_fderiv_of_isOpen half_open (by simp)).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  rw [defect_eq hφ ha.continuous hc hz]
  refine Eq.trans ?_ (native_tangent_integration n φ hφ a ha _ hw e he z hz v)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [secondTerm]
  rw [diff_eval hf (shift_mem hz e y)]

private lemma mixed_bound {K : Set Space} (hk : IsCompact K)
    {φ : Tang → ℝ} (hφ : nativeTangentialKernel φ)
    {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) (v : Tang) (w : Space) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Space → ℝ, tsupport f ⊆ K → ContDiffOn ℝ ∞ f Half →
      ∀ e ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Half,
        ‖defect φ e z a (secondTerm f v w)‖ ≤ B * gauge f e z := by
  obtain ⟨C, hp, hc⟩ := coefficient hk ha
  have hb : IsCompact BallY := isCompact_closedBall _ _
  obtain ⟨D, hd, hD⟩ := compact_bound hb hφ.1.continuous
  obtain ⟨P, hP, hP'⟩ := compact_bound hb
    (a := fun y => fderiv ℝ φ y v) ((hφ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)
  let R := D * (C * ‖((0, v) : Space)‖) + P * C
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R * ‖w‖, by positivity, fun f hs hf e he z hz => ?_⟩
  rw [mixed_eq hφ ha v w hf he.1 hz]
  refine gauge_bound hf hz ?_ ?_
  · intro y hy
    have h : y ∉ tsupport φ := fun h => hy (hφ.2.1 h)
    have hy' : fderiv ℝ φ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')
    simp [image_eq_zero_of_notMem_tsupport h, hy']
  intro y hy t
  let m := fderiv ℝ f t - fderiv ℝ f z
  have h₀ := he.1.le
  change ‖(φ y * fderiv ℝ a t (0, v) - fderiv ℝ φ y v * ((a z - a t) / e)) * m w‖ ≤ _
  by_cases ht : z ∈ K ∨ t ∈ K
  · obtain ⟨hu, hd'⟩ := hc z t e he (shift_size z h₀ hy) ht
    have hdv : ‖fderiv ℝ a t (0, v)‖ ≤ C * ‖((0, v) : Space)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))
    have hu' : ‖(a z - a t) / e‖ ≤ C := by
      rw [norm_div, Real.norm_of_nonneg h₀, div_le_iff₀ he.1]
      exact hu
    have hR : ‖φ y * fderiv ℝ a t (0, v) - fderiv ℝ φ y v * ((a z - a t) / e)‖ ≤ R := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hD y hy) hdv (norm_nonneg _) hd)
        (mul_le_mul (hP' y hy) hu' (norm_nonneg _) hP)
    rw [norm_mul]
    calc
      _ ≤ R * (‖m‖ * ‖w‖) :=
        mul_le_mul hR (m.le_opNorm _) (norm_nonneg _) hr
      _ = R * ‖w‖ * ‖m‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg h₀ (norm_nonneg _))) (by positivity)
  · have hm : m = 0 := by
      rw [not_or] at ht
      exact sub_eq_zero.mpr ((outside hs ht.2).trans (outside hs ht.1).symm)
    rw [hm, zero_apply, mul_zero, norm_zero]
    positivity

private lemma sum_le_gauge {ι : Type} [Fintype ι] (u c : ι → ℝ) (b : ℝ)
    (h : ∀ i, ‖u i‖ ≤ c i * b) : ‖∑ i, u i‖ ≤ (∑ i, c i) * b := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)

/-- The constant is fixed before the trial, radius and evaluation point.
The pure normal term cancels exactly. -/
theorem native_tangent_commutator (n : ℕ) : nativeTangentCommutator n := by
  unfold nativeTangentCommutator
  intro X H φ hφ L K hk
  let _ := L.enumI
  let _ := L.enumJ
  choose A _ha h₁ using fun i =>
    mixed_bound hk hφ (L.smoothA i) (L.tangential i) (L.innerDir i)
  choose B _hb h₂ using fun j => drift_bound hk hφ (L.smoothB j) (L.driftDir j)
  let C := (∑ i, A i) + ∑ j, B j
  let V := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨(C ^ 2 + 1) * (2 * (V + 1) ^ 2), by positivity, fun f hs hf e he z hz => ?_⟩
  let u := fun i => defect φ e z (L.A i) (secondTerm f (L.tangential i) (L.innerDir i))
  let v := fun j => defect φ e z (L.B j) (firstTerm f (L.driftDir j))
  let b := gauge f e z
  have h : ‖(∑ i, u i) + ∑ j, v j‖ ≤ C * b := by
    unfold C
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (sum_le_gauge u A b fun i => h₁ i f hs hf e he z hz)
      (sum_le_gauge v B b fun j => h₂ j f hs hf e he z hz))
  rw [decompose L hφ hf hz, ← sq_abs, ← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, mul_assoc (C ^ 2 + 1)]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (gauge_square hf hz e)
    (sq_nonneg b) (by positivity)

end DifferentialGeometry.PDE.RicciFlow
end
