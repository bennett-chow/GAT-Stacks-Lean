/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardReduction

/-! # Small interior slices selected from the strong first-order approximation -/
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

/-- Find one good slice for any prescribed height and squared-error thresholds. -/
def nativeFlatSliceCondition {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ d ∈ Ioo 0 δ,
    Integrable (fun x => F (d, x) ^ 2) ∧ (∫ x, F (d, x) ^ 2) ≤ η

/-- The trace input uses the approximants only in the first-order norm. -/
def nativeInwardSliceContract (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  let T := fun (w : X → ℝ) z => w z ^ 2 + ‖fderiv ℝ w z‖ ^ 2
  ∀ F : X → ℝ, ContDiffOn ℝ ∞ F H → Integrable (T F) ν →
    (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ H) ∧
      (∀ j, Integrable (T (F - v j)) ν) ∧
      Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
    nativeFlatSliceCondition F

/-- The ordinary graph approximation with only an interior slice condition. -/
def nativeSlicedGraphDensity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ L₀ : NativeInwardOperator n,
    let ν := volume.restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + ‖fderiv ℝ w z‖ ^ 2
    let G := fun (w : X → ℝ) z => T w z + nativeInwardApply L₀ w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      nativeFlatSliceCondition F →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

/-- Supply the good slice condition in the original first-order problem. -/
def nativeFlatSliceDensityContract (n : ℕ) : Prop :=
  nativeSlicedGraphDensity n → nativeFlatGraphDensity n

section Slice

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma normal_line {v : ℝ × Y → ℝ} (hv : ContDiff ℝ ∞ v)
    (x : Y) (h₀ : v (0, x) = 0) {d : ℝ} (hd : 0 < d) :
    v (d, x) ^ 2 ≤ d * ∫ t in Ioc 0 d, ‖fderiv ℝ v (t, x)‖ ^ 2 := by
  let g := fun t : ℝ => fderiv ℝ v (t, x) (1, 0)
  let b := fun t : ℝ => ‖fderiv ℝ v (t, x)‖ ^ 2
  have hc := (hv.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have hg : Continuous g := hc.clm_apply continuous_const
  have hb : Continuous b := hc.norm.pow 2
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => v (s, x)) (g t) t :=
    ((hv.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have he : (∫ t in Ioc 0 d, g t) = v (d, x) := by
    rw [← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hg.intervalIntegrable _ _), h₀, sub_zero]
  let a := v (d, x)
  have hi : IntegrableOn g (Ioc 0 d) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn b (Ioc 0 d) := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun _ : ℝ => a ^ 2) (Ioc 0 d) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hle (t : ℝ) : 2 * d * a * g t ≤ d ^ 2 * b t + a ^ 2 := by
    have ht : ‖g t‖ ≤ ‖fderiv ℝ v (t, x)‖ := by
      simpa [g, Prod.norm_def] using (fderiv ℝ v (t, x)).le_opNorm ((1, 0) : ℝ × Y)
    have hs : g t ^ 2 ≤ b t := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ht _
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg d), sq_nonneg (d * g t - a)]
  have h := integral_mono (hi.const_mul (2 * d * a)) ((hj.const_mul (d ^ 2)).add hconst) hle
  simp only [Pi.add_apply] at h
  rw [integral_add (hj.const_mul (d ^ 2)) hconst, integral_const_mul, integral_const_mul, he,
    setIntegral_const, Real.volume_real_Ioc_of_le hd.le, sub_zero, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hd
  change d * a ^ 2 ≤ d * (d * ∫ t in Ioc 0 d, b t)
  change 2 * d * a * a ≤ d ^ 2 * (∫ t in Ioc 0 d, b t) + d * a ^ 2 at h
  nlinarith only [h]

private lemma select_height {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {e : ℝ × Z → ℝ} (he : Integrable e ((volume.restrict (Ioi 0)).prod μ))
    (hn : ∀ z, 0 ≤ e z) {r : ℝ} (hr : 0 < r)
    (hb : (∫ z, e z ∂(volume.restrict (Ioi 0)).prod μ) < r ^ 2) :
    ∃ d ∈ Ioo 0 r, Integrable (fun y => e (d, y)) μ ∧ (∫ y, e (d, y) ∂μ) ≤ r := by
  by_contra! h
  have hi := he.integral_prod_left
  have hs : Ioo 0 r ⊆ Ioi (0 : ℝ) := fun _ hz => hz.1
  have hm := Measure.restrict_mono hs (le_refl (volume : Measure ℝ))
  have hc : IntegrableOn (fun _ : ℝ => r) (Ioo 0 r) := integrableOn_const measure_Ioo_lt_top.ne
  have ha : (∫ _ in Ioo 0 r, r) ≤ ∫ t in Ioo 0 r, ∫ y, e (t, y) ∂μ := by
    apply integral_mono_ae hc (hi.mono_measure hm)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hm he.prod_right_ae] with t ht ht'
    exact (h t ht ht').le
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hr.le, sub_zero, smul_eq_mul, ← sq] at ha
  rw [integral_prod e he] at hb
  exact hb.not_ge (ha.trans (integral_mono_measure hm
    (.of_forall fun t => integral_nonneg fun y => hn (t, y)) hi))

variable [MeasureSpace Y] [BorelSpace Y] [SigmaFinite (volume : Measure Y)]

private lemma line_control {v : ℝ × Y → ℝ} (hv : ContDiff ℝ ∞ v)
    (hz : ∀ x, v (0, x) = 0) {d : ℝ} (hd : 0 < d)
    {R : ℝ × Y → ℝ} (hi : Integrable R ((volume.restrict (Ioi 0)).prod volume))
    (hn : ∀ z, 0 ≤ R z) (hb : ∀ z : ℝ × Y, 0 < z.1 → ‖fderiv ℝ v z‖ ^ 2 ≤ R z) :
    Integrable (fun x => v (d, x) ^ 2) ∧
    (∫ x, v (d, x) ^ 2) ≤ d * ∫ z, R z ∂(volume.restrict (Ioi 0)).prod volume := by
  have ha : ∀ᵐ x : Y, v (d, x) ^ 2 ≤ d * ∫ t in Ioi 0, R (t, x) := by
    filter_upwards [hi.prod_left_ae] with x hx
    refine (normal_line hv x (hz x) hd).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    have hs : Ioc 0 d ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
    have hm := Measure.restrict_mono hs (le_refl (volume : Measure ℝ))
    have hc : Continuous (fun t : ℝ => ‖fderiv ℝ v (t, x)‖ ^ 2) :=
      ((hv.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).norm.pow 2
    refine le_trans ?_ (integral_mono_measure hm (.of_forall fun t => hn (t, x)) hx)
    exact setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hx.mono_measure hm) measurableSet_Ioc (fun t ht => hb (t, x) ht.1)
  have hc : Continuous (fun x => v (d, x) ^ 2) :=
    (hv.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
  have hj := hi.integral_prod_right.const_mul d
  have hl : Integrable (fun x => v (d, x) ^ 2) := hj.mono' hc.aestronglyMeasurable (by
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx)
  refine ⟨hl, (integral_mono_ae hl hj ha).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_symm R hi]

end Slice

private lemma error_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F v : Y → ℝ} {z : Y} (hf : DifferentiableAt ℝ F z) (hv : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ v z‖ ^ 2 ≤
      2 * (F z ^ 2 + ‖fderiv ℝ F z‖ ^ 2 + ((F - v) z ^ 2 + ‖fderiv ℝ (F - v) z‖ ^ 2)) := by
  rw [fderiv_sub hf hv]
  let a := fderiv ℝ F z
  let b := fderiv ℝ v z
  have h : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le a (a - b)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a‖ - ‖a - b‖),
    sq_nonneg (F z), sq_nonneg ((F - v) z)]

private lemma slice_sum {Y : Type*} [MeasureSpace Y] {f g e : Y → ℝ}
    (hm : AEStronglyMeasurable (fun y => f y ^ 2) volume) (he : Integrable e)
    (hg : Integrable (fun y => g y ^ 2)) (hb : ∀ y, (f y - g y) ^ 2 ≤ e y) :
    Integrable (fun y => f y ^ 2) ∧ (∫ y, f y ^ 2) ≤ 2 * ((∫ y, e y) + ∫ y, g y ^ 2) := by
  have hx (y : Y) : f y ^ 2 ≤ 2 * (e y + g y ^ 2) := by
    nlinarith only [hb y, sq_nonneg (f y - 2 * g y)]
  have hj := (he.add hg).const_mul (2 : ℝ)
  have hi : Integrable (fun y => f y ^ 2) := hj.mono' hm (by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx y)
  refine ⟨hi, (integral_mono hi hj hx).trans_eq ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add he hg]

/-- At scale r choose first-order squared error below r². One height
below r has slice error at most r, while integration along normal lines
bounds the approximant at every such height. -/
theorem native_inward_slice (n : ℕ) : nativeInwardSliceContract n := by
  unfold nativeInwardSliceContract
  intro X H ν T F hF hi hv δ η hδ hη
  let Y := EuclideanSpace ℝ (Fin n)
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  have hν : ν = (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Y) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    exact congrArg volume.restrict (Set.ext fun z =>
      ⟨fun h => ⟨h, mem_univ z.2⟩, fun h => h.1⟩)
  have hn (w : X → ℝ) (z : X) : 0 ≤ T w z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let I := ∫ z, T F z ∂ν
  have hI : 0 ≤ I := integral_nonneg (hn F)
  let C := 2 * (1 + 2 * (I + 1))
  have hc : 0 < C := by unfold C; positivity
  let r := min δ (min 1 (η / C))
  have hr : 0 < r := lt_min hδ (lt_min zero_lt_one (div_pos hη hc))
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrη : r * C ≤ η := (le_div_iff₀ hc).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨v, hv', he, hl⟩ := hv
  obtain ⟨j, hj⟩ := (hl.eventually (gt_mem_nhds (pow_pos hr 2))).exists
  let e := T (F - v j)
  change (∫ z, e z ∂ν) < r ^ 2 at hj
  have hei : Integrable e ν := he j
  obtain ⟨d, hd, hde, hde'⟩ := select_height (hν ▸ hei) (hn _) hr (hν ▸ hj)
  let R := fun z => 2 * (T F z + e z)
  have hri : Integrable R ν := (hi.add hei).const_mul _
  have hrg : (∫ z, R z ∂ν) ≤ 2 * (I + 1) := by
    unfold R
    rw [integral_const_mul, integral_add hi hei]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (hj.le.trans (pow_le_one₀ hr.le hr₁)) _) (by norm_num)
  have hz (x : Y) : v j (0, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun ha => (lt_irrefl (0 : ℝ)) ((hv' j).2 ha)
  have hb (z : X) (hz : 0 < z.1) : ‖fderiv ℝ (v j) z‖ ^ 2 ≤ R z :=
    error_bound ((hF.contDiffAt (hh.mem_nhds hz)).differentiableAt (by simp))
      ((hv' j).1.differentiable (by simp) z)
  obtain ⟨hvd, hbd⟩ := line_control (hv' j).1 hz hd.1 (hν ▸ hri)
    (fun z => mul_nonneg (by norm_num) (add_nonneg (hn _ _) (hn _ _))) hb
  rw [← hν] at hbd
  have hfc : Continuous (fun x : Y => F (d, x)) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hd.1)
  obtain ⟨hfd, hle⟩ := slice_sum (f := fun x => F (d, x)) (g := fun x => v j (d, x))
    (hfc.pow 2).aestronglyMeasurable hde hvd (fun x => le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨d, ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩, hfd, hle.trans (le_trans ?_ hrη)⟩
  have hh' := hbd.trans (mul_le_mul_of_nonneg_left hrg hd.1.le)
  have hx := hh'.trans (mul_le_mul_of_nonneg_right hd.2.le (by positivity))
  unfold C
  linarith only [hde', hx]

/-- The genuine first-order approximants supply the slice hypothesis.
The graph norm controls the first-order integral on the open side. -/
theorem native_flat_slice_density (n : ℕ) : nativeFlatSliceDensityContract n := by
  unfold nativeFlatSliceDensityContract nativeFlatGraphDensity
  intro hd X H L₀ ν T G O L ho hl hs F hL hF hz hi hv
  apply hd L₀ O L ho hl hs F hL hF hz hi
  apply native_inward_slice n F hF
  · have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
    have hc : ContinuousOn (T F) H := (hF.continuousOn.pow 2).add
      ((hF.continuousOn_fderiv_of_isOpen hh (by simp)).norm.pow 2)
    apply hi.mono' (hc.aestronglyMeasurable hh.measurableSet)
    filter_upwards with z
    have hn : 0 ≤ T F z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · obtain ⟨v, hv', he, ht⟩ := hv
    exact ⟨v, fun j => ⟨(hv' j).1, (hv' j).2.trans inter_subset_right⟩, he, ht⟩

end DifferentialGeometry.PDE.RicciFlow
end
