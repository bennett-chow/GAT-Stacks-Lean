/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardSlice
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Inward translation and boundary correction of second-order trials -/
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

/-- The ordinary squared error through order two, using full operator norms. -/
def nativeJetSquare {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (z : X) : ℝ :=
  f z ^ 2 + ‖fderiv ℝ f z‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ f) z‖ ^ 2

/-- Uniform over all small shifts into the open half-space, including tangential ones. -/
def nativeInwardShiftContract (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  ∀ {Y : Type} [NormedAddCommGroup Y] (f : X → Y), ContinuousOn f H →
    Integrable (fun z => ‖f z‖ ^ 2) ν → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a : X, 0 ≤ a.1 → ‖a‖ < δ →
      Integrable (fun z => ‖f (z + a) - f z‖ ^ 2) ν ∧
      (∫ z, ‖f (z + a) - f z‖ ^ 2 ∂ν) ≤ ε

/-- The slice condition concerns only tangential derivatives of the smoothed trial. -/
def nativeSmallJetSlices {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ d ∈ Ioo 0 δ,
    Integrable (nativeJetSquare (fun x => u (d, x))) ∧
    (∫ x, nativeJetSquare (fun y => u (d, y)) x) ≤ η

/-- Smooth ambient trials for the intermediate functions with full second derivatives. -/
def nativeInwardJetDensity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  let ν := volume.restrict H
  ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ u : X → ℝ, tsupport u ⊆ L → ContDiffOn ℝ ∞ u H →
      Integrable (nativeJetSquare u) ν → nativeSmallJetSlices u →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧
        Integrable (nativeJetSquare (w - u)) ν ∧ (∫ z, nativeJetSquare (w - u) z ∂ν) ≤ ε

/-- The tangential smoothing task. Only the intermediate trial u must
have all second derivatives in L². -/
def nativeInwardRegularization (n : ℕ) : Prop :=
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
      ∀ ε : ℝ, 0 < ε → ∃ u : X → ℝ, ContDiffOn ℝ ∞ u H ∧ HasCompactSupport u ∧
        tsupport u ⊆ O ∧ Integrable (nativeJetSquare u) ν ∧ nativeSmallJetSlices u ∧
        Integrable (G (u - F)) ν ∧ (∫ z, G (u - F) z ∂ν) ≤ ε

/-- Reduce the original graph trial to the intermediate regularization. -/
def nativeInwardJetContract (n : ℕ) : Prop :=
  nativeInwardRegularization n → nativeSlicedGraphDensity n

open scoped ENNReal

private lemma l2_square {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] (v : Lp Y 2 μ) :
    ‖v‖ ^ 2 = ∫ z, ‖v z‖ ^ 2 ∂μ := by
  have hn : 0 ≤ ∫ z, ‖v z‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def, (Lp.memLp v).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hn]

private lemma whole_shift {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] [NormedAddCommGroup Y]
    {f : X → Y} (hf : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : X, ‖a‖ < δ →
      Integrable (fun z => ‖f (z + a) - f z‖ ^ 2) ∧
      (∫ z, ‖f (z + a) - f z‖ ^ 2) ≤ ε := by
  let u := hf.toLp f
  let τ := fun a : X =>
    Lp.compMeasurePreserving (fun z => z + a) (measurePreserving_add_right volume a) u
  let g : C(X, C(X, X)) := (ContinuousMap.mk (fun p : X × X => p.2 + p.1)
    (continuous_snd.add continuous_fst)).curry
  have hc : Continuous τ := continuous_const.compMeasurePreservingLp g.continuous
    (fun a => measurePreserving_add_right volume a) (by norm_num)
  have h₀ : τ 0 = u := by
    simp only [τ, add_zero]
    exact Lp.compMeasurePreserving_id_apply u
  have ht : Tendsto (fun a => ‖τ a - u‖ ^ 2) (𝓝 0) (𝓝 (‖τ 0 - u‖ ^ 2)) :=
    ((hc.sub (continuous_const (y := u))).norm.pow 2).tendsto 0
  simp only [h₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at ht
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have ha' : ‖τ a - u‖ ^ 2 < ε := hb (by simpa using ha)
  have hu : u =ᵐ[volume] f := hf.coeFn_toLp
  have he : (fun z => ‖(τ a - u) z‖ ^ 2) =ᵐ[volume] fun z => ‖f (z + a) - f z‖ ^ 2 := by
    have hm := measurePreserving_add_right (volume : Measure X) a
    filter_upwards [Lp.coeFn_sub (τ a) u, Lp.coeFn_compMeasurePreserving u hm, hu,
      hm.quasiMeasurePreserving.ae hu] with z hz hz' hz₀ hz₁
    change τ a z = u (z + a) at hz'
    rw [hz, Pi.sub_apply, hz', hz₀, show u (z + a) = f (z + a) from hz₁]
  have hv := Lp.memLp (τ a - u)
  refine ⟨((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).congr he, ?_⟩
  rw [l2_square, integral_congr_ae he] at ha'
  exact ha'.le

/-- Extend by zero just for the L² translation argument. The translated
point stays on the original open side. No derivative of this extension
is taken. -/
theorem native_inward_shift (n : ℕ) : nativeInwardShiftContract n := by
  unfold nativeInwardShiftContract
  intro X H ν Y _ f hf hi ε hε
  have hh : MeasurableSet H := (isOpen_lt continuous_const continuous_fst).measurableSet
  have hl : MemLp (H.indicator f) 2 volume := (memLp_indicator_iff_restrict hh).mpr
    ((memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hh)).mpr hi)
  let : (volume : Measure X).IsAddHaarMeasure := by
    unfold X
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨δ, hδ, hb⟩ := whole_shift hl hε
  refine ⟨δ, hδ, fun a ha he => ?_⟩
  obtain ⟨hi', he'⟩ := hb a he
  have hq : (fun z => ‖H.indicator f (z + a) - H.indicator f z‖ ^ 2) =ᵐ[ν]
      fun z => ‖f (z + a) - f z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hh] with z hz
    have hz' : z + a ∈ H := add_pos_of_pos_of_nonneg hz ha
    rw [indicator_of_mem hz', indicator_of_mem hz]
  refine ⟨hi'.integrableOn.congr hq, ?_⟩
  rw [← integral_congr_ae hq]
  exact (setIntegral_le_integral hi' (.of_forall fun _ => sq_nonneg _)).trans he'

section Jets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma jet_cont {H : Set X} (hh : IsOpen H) {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u H) :
    ContinuousOn (nativeJetSquare u) H := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) H := hu.fderiv_of_isOpen hh (by simp)
  exact ((hu.continuousOn.pow 2).add (hd.continuousOn.norm.pow 2)).add
    ((hd.continuousOn_fderiv_of_isOpen hh (by simp)).norm.pow 2)

private lemma jet_nonneg (u : X → ℝ) (z : X) : 0 ≤ nativeJetSquare u z :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private lemma second_sub {u v : X → ℝ} {z : X} (hu : ContDiffAt ℝ ∞ u z)
    (hv : ContDiffAt ℝ ∞ v z) :
    fderiv ℝ (fderiv ℝ (u - v)) z =
      fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ v) z := by
  have he : fderiv ℝ (u - v) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp),
      (hv.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
    exact fderiv_sub (hy.differentiableAt one_ne_zero) (hy'.differentiableAt one_ne_zero)
  rw [he.fderiv_eq]
  exact fderiv_sub ((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)

private lemma jet_shift (u : X → ℝ) (a z : X)
    (hu : ContDiffAt ℝ ∞ u z) (ha : ContDiffAt ℝ ∞ u (z + a)) :
    nativeJetSquare ((fun y => u (y + a)) - u) z =
      ‖u (z + a) - u z‖ ^ 2 + ‖fderiv ℝ u (z + a) - fderiv ℝ u z‖ ^ 2 +
      ‖fderiv ℝ (fderiv ℝ u) (z + a) - fderiv ℝ (fderiv ℝ u) z‖ ^ 2 := by
  have hv : ContDiffAt ℝ ∞ (fun y => u (y + a)) z :=
    ha.comp z (contDiffAt_id.add contDiffAt_const)
  have he : fderiv ℝ (fun y => u (y + a)) = fun y => fderiv ℝ u (y + a) :=
    funext fun _ => fderiv_comp_add_right _
  rw [nativeJetSquare, second_sub hv hu, fderiv_sub (hv.differentiableAt (by simp))
    (hu.differentiableAt (by simp)), he, fderiv_comp_add_right, Real.norm_eq_abs, sq_abs]
  rfl

end Jets

variable {n : ℕ}
local notation "Tang" => EuclideanSpace ℝ (Fin n)
local notation "Space" => ℝ × Tang
local notation "Half" => (Set.ofPred fun z : Space => 0 < Prod.fst z)
local notation "Vol" => (Measure.restrict volume Half)

private lemma choose_shift {u : Space → ℝ} (hu : ContDiffOn ℝ ∞ u Half)
    (hi : Integrable (nativeJetSquare u) Vol) (hs : nativeSmallJetSlices u)
    {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η) :
    ∃ d ∈ Ioo 0 r,
      Integrable (nativeJetSquare (fun x => u (d, x))) ∧
      (∫ x, nativeJetSquare (fun y => u (d, y)) x) ≤ η ∧
      Integrable (nativeJetSquare ((fun z => u (z + (d, 0))) - u)) Vol ∧
      (∫ z, nativeJetSquare ((fun y => u (y + (d, 0))) - u) z ∂Vol) ≤ ε := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Half := hu.fderiv_of_isOpen hh (by simp)
  have hε' : 0 < ε / 3 := by positivity
  have hshift {Y : Type} [NormedAddCommGroup Y] (f : Space → Y) (hf : ContinuousOn f Half)
      (hle : ∀ z, ‖f z‖ ^ 2 ≤ nativeJetSquare u z) :=
    native_inward_shift n f hf (hi.mono'
      ((hf.norm.pow 2).aestronglyMeasurable hh.measurableSet) (by
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hle z)) _ hε'
  obtain ⟨a, ha, h₀⟩ := hshift u hu.continuousOn (fun z => by
    rw [Real.norm_eq_abs, sq_abs, nativeJetSquare]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  obtain ⟨b, hb, h₁⟩ := hshift (fderiv ℝ u) hd.continuousOn (fun _ =>
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
  obtain ⟨c, hc, h₂⟩ := hshift (fderiv ℝ (fderiv ℝ u))
    (hd.continuousOn_fderiv_of_isOpen hh (by simp)) (fun _ =>
      le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  obtain ⟨d, ⟨hd₀, hd'⟩, hdi, hds⟩ :=
    hs _ η (lt_min hr (lt_min ha (lt_min hb hc))) hη
  simp only [lt_min_iff] at hd'
  let p : Space := (d, 0)
  have hpd : ‖p‖ = d := by simp [p, Prod.norm_def, abs_of_pos hd₀, hd₀.le]
  obtain ⟨i₀, b₀⟩ := h₀ p hd₀.le (hpd.trans_lt hd'.2.1)
  obtain ⟨i₁, b₁⟩ := h₁ p hd₀.le (hpd.trans_lt hd'.2.2.1)
  obtain ⟨i₂, b₂⟩ := h₂ p hd₀.le (hpd.trans_lt hd'.2.2.2)
  have he : nativeJetSquare ((fun y => u (y + p)) - u) =ᵐ[Vol] fun z =>
      ‖u (z + p) - u z‖ ^ 2 + ‖fderiv ℝ u (z + p) - fderiv ℝ u z‖ ^ 2 +
      ‖fderiv ℝ (fderiv ℝ u) (z + p) - fderiv ℝ (fderiv ℝ u) z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hh.measurableSet] with z hz
    exact jet_shift u p z (hu.contDiffAt (hh.mem_nhds hz))
      (hu.contDiffAt (hh.mem_nhds (show z + p ∈ Half from add_pos hz hd₀)))
  refine ⟨d, ⟨hd₀, hd'.1⟩, hdi, hds, (integrable_congr he).mpr ((i₀.add i₁).add i₂), ?_⟩
  have i₃ : Integrable (fun z => ‖u (z + p) - u z‖ ^ 2 +
      ‖fderiv ℝ u (z + p) - fderiv ℝ u z‖ ^ 2) Vol := i₀.add i₁
  rw [integral_congr_ae he, integral_add i₃ i₂, integral_add i₀ i₁]
  linarith only [b₀, b₁, b₂]

section Product

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma iter_two (f : A → ℝ) (x : A) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

private lemma iter_bound {f : A → ℝ} (hf : ContDiff ℝ ∞ f) (L : B →L[ℝ] A)
    (hl : ‖L‖ ≤ 1) (x : B) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ Real.sqrt (nativeJetSquare f (L x)) := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · simpa using (show ‖L‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg L) hl)
  apply Real.le_sqrt_of_sq_le
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · rw [norm_iteratedFDeriv_one]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  · rw [iter_two]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma iter_mul_bound {f g : A → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : A) {a b : ℝ} (ha : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f x‖ ≤ a)
    (hb : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g x‖ ≤ b)
    (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => f z * g z) x‖ ≤ 4 * a * b := by
  have ha' := (norm_nonneg _).trans (ha 0 (by decide))
  have hb' := (norm_nonneg _).trans (hb 0 (by decide))
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a * b := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hil := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact ha i (hil.trans hk)
      · exact hb _ ((Nat.sub_le k i).trans hk)
    _ = (2 : ℝ) ^ k * a * b := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans_eq (by norm_num)

private lemma product_jet {f : A → ℝ} {g : B → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : A × B) :
    nativeJetSquare (fun p : A × B => f p.1 * g p.2) z ≤
      48 * nativeJetSquare f z.1 * nativeJetSquare g z.2 := by
  let L := ContinuousLinearMap.fst ℝ A B
  let P := ContinuousLinearMap.snd ℝ A B
  have h (k : ℕ) (hk : k ≤ 2) := pow_le_pow_left₀ (norm_nonneg _)
    (iter_mul_bound (hf.comp L.contDiff) (hg.comp P.contDiff) z
      (iter_bound hf L (ContinuousLinearMap.norm_fst_le ..) z)
      (iter_bound hg P (ContinuousLinearMap.norm_snd_le ..) z) k hk) 2
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [iter_two] at h₂
  refine (add_le_add (add_le_add h₀ h₁) h₂).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt (jet_nonneg _ _)]
  change 4 ^ 2 * nativeJetSquare f z.1 * nativeJetSquare g z.2 +
    4 ^ 2 * nativeJetSquare f z.1 * nativeJetSquare g z.2 +
    4 ^ 2 * nativeJetSquare f z.1 * nativeJetSquare g z.2 = _
  ring

end Product

private lemma jet_compact {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (nativeJetSquare f) := by
  have ha := continuousOn_univ.mp (jet_cont isOpen_univ hf.contDiffOn)
  apply ha.integrable_of_hasCompactSupport
  apply hc.mono'
  intro z hz
  by_contra h
  have hd := image_eq_zero_of_notMem_tsupport
    (fun hu => h (tsupport_fderiv_subset ℝ hu))
  have hd' := image_eq_zero_of_notMem_tsupport
    (fun hu => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hu)))
  exact hz (by simp [nativeJetSquare, image_eq_zero_of_notMem_tsupport h, hd, hd'])

private lemma strip_integral {f : ℝ → ℝ} {g : Tang → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hi : Integrable (nativeJetSquare f)) (hj : Integrable (nativeJetSquare g)) :
    let w := fun z : Space => f z.1 * g z.2
    Integrable (nativeJetSquare w) Vol ∧ (∫ z, nativeJetSquare w z ∂Vol) ≤
      (48 * ∫ t, nativeJetSquare f t) * ∫ y, nativeJetSquare g y := by
  intro w
  have hw : ContDiff ℝ ∞ w := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  have hc := continuousOn_univ.mp (jet_cont isOpen_univ hw.contDiffOn)
  have hm : Integrable (fun z : Space => 48 * nativeJetSquare f z.1 * nativeJetSquare g z.2) := by
    rw [Measure.volume_eq_prod]
    exact (hi.const_mul 48).mul_prod hj
  have hi' : Integrable (nativeJetSquare w) := hm.mono' hc.aestronglyMeasurable (by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (jet_nonneg _ _)]
    exact product_jet hf hg z)
  refine ⟨hi'.integrableOn, (setIntegral_le_integral hi'
    (.of_forall (jet_nonneg w))).trans ((integral_mono hi' hm (product_jet hf hg)).trans_eq ?_)⟩
  rw [Measure.volume_eq_prod, integral_prod_mul (fun t => 48 * nativeJetSquare f t)
    (nativeJetSquare g), integral_const_mul]

private def adjusted (u : Space → ℝ) (β : ℝ → ℝ) (d : ℝ) (z : Space) : ℝ :=
  Real.smoothTransition (1 + 2 * z.1 / d) * (u (z + (d, 0)) - β z.1 * u (d, z.2))

private lemma smooth_adjusted {u : Space → ℝ} {β : ℝ → ℝ} {d : ℝ}
    (hu : ContDiffOn ℝ ∞ u Half) (hb : ContDiff ℝ ∞ β) (hd : 0 < d) :
    ContDiff ℝ ∞ (adjusted u β d) := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hg : ContDiff ℝ ∞ (fun z : Space => u (d, z.2)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_snd) (fun _ => hd)
  have hc : ContDiff ℝ ∞ (fun z : Space => Real.smoothTransition (1 + 2 * z.1 / d)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.add ((contDiff_const.mul contDiff_fst).div_const d))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < z.1 + d
  · have ht : ContDiffAt ℝ ∞ (fun y : Space => u (y + (d, 0))) z :=
      (hu.contDiffAt (hh.mem_nhds (show z + (d, 0) ∈ Half from hz))).comp z
        (contDiffAt_id.add contDiffAt_const)
    exact hc.contDiffAt.mul (ht.sub (((hb.comp contDiff_fst).mul hg).contDiffAt))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hlt : z.1 < -(d / 2) := by linarith
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    have hy' : 1 + 2 * y.1 / d ≤ 0 := by
      have : y.1 < -(d / 2) := hy
      have h : 2 * y.1 / d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
      linarith only [h]
    rw [adjusted, Real.smoothTransition.zero_of_nonpos hy', zero_mul]

private lemma adjusted_support {L K : Set Space} {u : Space → ℝ} {β : ℝ → ℝ} {d r : ℝ}
    (hu : tsupport u ⊆ L) (hk : IsCompact K) (hr : Metric.cthickening r L ⊆ interior K)
    (hb : tsupport β ⊆ Metric.ball (0 : ℝ) (r / 2)) (hd : d ∈ Ioo 0 (r / 2)) :
    tsupport (adjusted u β d) ⊆ K := by
  refine closure_minimal ?_ hk.isClosed
  intro z hz
  apply interior_subset
  apply hr
  by_cases h : u (z + (d, 0)) = 0
  · have hc : β z.1 ≠ 0 := fun he => hz (by simp [adjusted, h, he])
    have hg : u (d, z.2) ≠ 0 := fun he => hz (by simp [adjusted, h, he])
    have hβ := hb (subset_tsupport β hc)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hβ
    apply Metric.mem_cthickening_of_dist_le z (d, z.2) r L (hu (subset_tsupport u hg))
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have h₁ := abs_sub z.1 d
    rw [abs_of_pos hd.1] at h₁
    linarith [hd.2]
  · apply Metric.mem_cthickening_of_dist_le z (z + (d, 0)) r L (hu (subset_tsupport u h))
    rw [dist_self_add_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      Real.norm_eq_abs, abs_of_pos hd.1]
    linarith [hd.1, hd.2]

private lemma square_diff_norm {Y : Type*} [NormedAddCommGroup Y] (a b : Y) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,
    sq_nonneg (‖a‖ - ‖b‖)]

private lemma jet_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g w : X → ℝ} {z : X} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (he : w =ᶠ[𝓝 z] f - g) :
    nativeJetSquare w z ≤ 2 * (nativeJetSquare f z + nativeJetSquare g z) := by
  have hd : fderiv ℝ w =ᶠ[𝓝 z] fderiv ℝ (f - g) :=
    he.eventuallyEq_nhds.mono fun _ h => h.fderiv_eq
  rw [nativeJetSquare, he.eq_of_nhds, he.fderiv_eq, hd.fderiv_eq, second_sub hf hg,
    fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)), Pi.sub_apply]
  unfold nativeJetSquare
  linarith only [square_diff_norm (fderiv ℝ f z) (fderiv ℝ g z),
    square_diff_norm (fderiv ℝ (fderiv ℝ f) z) (fderiv ℝ (fderiv ℝ g) z),
    show (f z - g z) ^ 2 ≤ 2 * (f z ^ 2 + g z ^ 2) by nlinarith [sq_nonneg (f z + g z)]]

private lemma combine_errors {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {ε : ℝ} (hi : Integrable f μ) (hj : Integrable g μ)
    (ha : (∫ z, f z ∂μ) ≤ ε / 4) (hb : (∫ z, g z ∂μ) ≤ ε / 4)
    (hm : AEStronglyMeasurable h μ) (hn : ∀ z, 0 ≤ h z)
    (hle : ∀ᵐ z ∂μ, h z ≤ 2 * (f z + g z)) :
    Integrable h μ ∧ (∫ z, h z ∂μ) ≤ ε := by
  have hk := (hi.add hj).const_mul (2 : ℝ)
  have hh : Integrable h μ := hk.mono' hm (by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact hz)
  refine ⟨hh, (integral_mono_ae hh hk hle).trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hi hj]
  linarith only [ha, hb]

private lemma correction_error {u : Space → ℝ} {β : ℝ → ℝ} {d : ℝ} (hu : ContDiffOn ℝ ∞ u Half)
    (hb : ContDiff ℝ ∞ β) (hd : 0 < d) (z : Space) (hz : z ∈ Half) :
    nativeJetSquare (adjusted u β d - u) z ≤
      2 * (nativeJetSquare ((fun y => u (y + (d, 0))) - u) z +
        nativeJetSquare (fun y : Space => β y.1 * u (d, y.2)) z) := by
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hv : ContDiffOn ℝ ∞ (fun y : Space => u (y + (d, 0))) Half :=
    hu.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy => add_pos hy hd)
  have hg : ContDiff ℝ ∞ (fun y : Space => u (d, y.2)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_snd) (fun _ => hd)
  apply jet_error ((hv.sub hu).contDiffAt (hh.mem_nhds hz))
    (((hb.comp contDiff_fst).mul hg).contDiffAt)
  filter_upwards [hh.mem_nhds hz] with y hy
  have ht : 1 ≤ 1 + 2 * y.1 / d :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hy)) hd.le)
  simp only [Pi.sub_apply, adjusted, Real.smoothTransition.one_of_one_le ht, one_mul,
    Function.comp_apply]
  ring

/-- Correct only the value of the translated trial at the boundary.
The exterior transition is identically one on the open half-space. -/
theorem native_inward_jet_density (n : ℕ) : nativeInwardJetDensity n := by
  unfold nativeInwardJetDensity
  intro X H ν O L ho hl hs u hu hf hi ht ε hε
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  obtain ⟨K, hk, hlk, hko⟩ := exists_compact_between hl ho hs
  obtain ⟨r, hr, hrl⟩ := hl.exists_cthickening_subset_open isOpen_interior hlk
  obtain ⟨β, hsβ, hcβ, hb, _, hb₀⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr))
  have hiβ := jet_compact hb hcβ
  let C := 48 * ∫ t, nativeJetSquare β t
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg (jet_nonneg β))
  have he : 0 < ε / 4 := by positivity
  obtain ⟨d, hd, hdj, hdg, hid, hed⟩ :=
    choose_shift hf hi ht (half_pos hr) he (div_pos he (add_pos_of_nonneg_of_pos hc one_pos))
  let g := fun x => u (d, x)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => hd.1)
  obtain ⟨hig, hbg⟩ := strip_integral hb hg hiβ hdj
  have hle : C * (∫ x, nativeJetSquare g x) ≤ ε / 4 := by
    have hk' := (le_div_iff₀ (add_pos_of_nonneg_of_pos hc one_pos)).mp hdg
    change (∫ x, nativeJetSquare g x) * (C + 1) ≤ ε / 4 at hk'
    have hnn : 0 ≤ ∫ x, nativeJetSquare g x := integral_nonneg (jet_nonneg g)
    linarith only [hk', hnn]
  have hw := smooth_adjusted hf hb hd.1
  have hwk := adjusted_support hu hk hrl hsβ hd
  have hwc : HasCompactSupport (adjusted u β d) := hk.of_isClosed_subset (isClosed_tsupport _) hwk
  refine ⟨adjusted u β d, hw, hwc, hwk.trans hko, ?_, ?_⟩
  · rintro ⟨t, x⟩ (h : t = 0)
    simp [adjusted, h, hb₀]
  · exact combine_errors hid hig hed (hbg.trans hle)
      ((jet_cont hh (hw.contDiffOn.sub hf)).aestronglyMeasurable hh.measurableSet)
      (jet_nonneg _) ((ae_restrict_mem hh.measurableSet).mono (correction_error hf hb hd.1))

private def graphError (L : NativeInwardOperator n) (u : Space → ℝ) (z : Space) : ℝ :=
  u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2 + nativeInwardApply L u z ^ 2

private lemma graph_nonneg (L : NativeInwardOperator n) (u : Space → ℝ) (z : Space) :
    0 ≤ graphError L u z :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private lemma graph_cont (L : NativeInwardOperator n) {u : Space → ℝ}
    (hu : ContDiffOn ℝ ∞ u Half) : ContinuousOn (graphError L u) Half := by
  let _ := L.enumI
  let _ := L.enumJ
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Half := hu.fderiv_of_isOpen hh (by simp)
  have hd' := hd.continuousOn_fderiv_of_isOpen hh (by simp)
  have h₁ (v : Space) : ContinuousOn (fun z => fderiv ℝ u z v) Half :=
    hd.continuousOn.clm_apply continuousOn_const
  have h₂ (v w : Space) : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ u) z v w) Half :=
    (hd'.clm_apply continuousOn_const).clm_apply continuousOn_const
  have ha : ContinuousOn (nativeInwardApply L u) Half := by
    unfold nativeInwardApply
    apply ContinuousOn.add
    · apply ContinuousOn.add (h₂ _ _)
      exact continuousOn_finsetSum _ fun i _ =>
        (L.smoothA i).continuous.continuousOn.mul (h₂ _ _)
    · exact continuousOn_finsetSum _ fun j _ =>
        (L.smoothB j).continuous.continuousOn.mul (h₁ _)
  exact ((hu.continuousOn.pow 2).add (hd.continuousOn.norm.pow 2)).add (ha.pow 2)

private lemma apply_sub (L : NativeInwardOperator n) {f g : Space → ℝ} {z : Space}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    nativeInwardApply L (f - g) z = nativeInwardApply L f z - nativeInwardApply L g z := by
  simp only [nativeInwardApply, second_sub hf hg,
    fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma graph_diff (L : NativeInwardOperator n) {w u F : Space → ℝ} {z : Space}
    (hw : ContDiffAt ℝ ∞ w z) (hu : ContDiffAt ℝ ∞ u z) (hf : ContDiffAt ℝ ∞ F z) :
    graphError L (w - F) z ≤ 2 * (graphError L (w - u) z + graphError L (u - F) z) := by
  have he {Y : Type} [NormedAddCommGroup Y] (a b c : Y) :
      ‖a - c‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2) := by
    simpa only [sub_sub_sub_cancel_right, norm_sub_rev c b] using square_diff_norm (a - b) (c - b)
  have hs (a b c : ℝ) : (a - c) ^ 2 ≤ 2 * ((a - b) ^ 2 + (b - c) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using he a b c
  have dw := hw.differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  have df := hf.differentiableAt (by simp)
  simp only [graphError, Pi.sub_apply, fderiv_sub dw df, fderiv_sub dw du, fderiv_sub du df,
    apply_sub L hw hf, apply_sub L hw hu, apply_sub L hu hf]
  linarith only [hs (w z) (u z) (F z), he (fderiv ℝ w z) (fderiv ℝ u z) (fderiv ℝ F z),
    hs (nativeInwardApply L w z) (nativeInwardApply L u z) (nativeInwardApply L F z)]

private def coeffSize (L : NativeInwardOperator n) (z : Space) : ℝ :=
  let _ := L.enumI
  let _ := L.enumJ
  1 + (∑ i, |L.A i z| * ‖((0, L.tangential i) : Space)‖ * ‖L.innerDir i‖) +
    ∑ j, |L.B j z| * ‖L.driftDir j‖

private lemma point_graph (L : NativeInwardOperator n) (u : Space → ℝ) (z : Space) :
    |nativeInwardApply L u z| ≤ coeffSize L z * Real.sqrt (nativeJetSquare u z) := by
  let _ := L.enumI
  let _ := L.enumJ
  let R := Real.sqrt (nativeJetSquare u z)
  let D := fderiv ℝ u z
  let E := fderiv ℝ (fderiv ℝ u) z
  have hd : ‖D‖ ≤ R := Real.le_sqrt_of_sq_le
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
  have he : ‖E‖ ≤ R := Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h₁ (v : Space) : |D v| ≤ R * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h₂ (v w : Space) : |E v w| ≤ R * ‖v‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((E v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((E.le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _))
  unfold nativeInwardApply coeffSize
  simp only [add_mul, Finset.sum_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · simpa [Prod.norm_def] using h₂ (1, 0) (1, 0)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₂ _ _) (abs_nonneg _)).trans_eq (by unfold R; ring)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _)).trans_eq (by unfold R; ring)

open private transfer_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity
open private sub_support from RicciFlow.Geometry.Flow.RicciFlow.NativeInwardGraph

private lemma compact_graph (L : NativeInwardOperator n) {K : Set Space} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space → ℝ, tsupport u ⊆ K → ContDiffOn ℝ ∞ u Half →
      Integrable (nativeJetSquare u) Vol →
      Integrable (graphError L u) Vol ∧
      (∫ z, graphError L u z ∂Vol) ≤ C * ∫ z, nativeJetSquare u z ∂Vol := by
  let _ := L.enumI
  let _ := L.enumJ
  have hc : Continuous (coeffSize L) := by
    unfold coeffSize
    apply Continuous.add
    · apply Continuous.add continuous_const
      exact continuous_finsetSum _ fun i _ =>
        ((L.smoothA i).continuous.abs.mul continuous_const).mul continuous_const
    · exact continuous_finsetSum _ fun j _ => (L.smoothB j).continuous.abs.mul continuous_const
  obtain ⟨B, hb⟩ := hk.bddAbove_image hc.continuousOn
  refine ⟨1 + B ^ 2, by positivity, fun u hs hu hi => ?_⟩
  have hh : IsOpen Half := isOpen_lt continuous_const continuous_fst
  apply transfer_bound hi ((graph_cont L hu).aestronglyMeasurable hh.measurableSet)
    (graph_nonneg L u)
  filter_upwards with z
  have hd : nativeInwardApply L u z ^ 2 ≤ B ^ 2 * nativeJetSquare u z := by
    by_cases hz : z ∈ K
    · have he := (point_graph L u z).trans (mul_le_mul_of_nonneg_right
        (hb (mem_image_of_mem _ hz)) (Real.sqrt_nonneg _))
      have ha := pow_le_pow_left₀ (abs_nonneg _) he 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (jet_nonneg u z)] at ha
    · have ht : z ∉ tsupport u := fun ha => hz (hs ha)
      have h₁ := image_eq_zero_of_notMem_tsupport
        (fun ha => ht (tsupport_fderiv_subset ℝ ha))
      have h₂ := image_eq_zero_of_notMem_tsupport
        (fun ha => ht (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ ha)))
      have h₀ : nativeInwardApply L u z = 0 := by simp [nativeInwardApply, h₁, h₂]
      rw [h₀, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (jet_nonneg _ _)
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_right (sq_nonneg _)) hd

/-- First regularize in the tangential directions, then apply the proved
boundary construction in the full second-order norm on a compact buffer. -/
theorem native_inward_jet (n : ℕ) : nativeInwardJetContract n := by
  unfold nativeInwardJetContract nativeSlicedGraphDensity
  intro hd X H L₀ ν T G O L ho hl hs F hL hF hz hi ht ε hε
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  obtain ⟨K, hk, hlk, hko⟩ := exists_compact_between hl ho hs
  obtain ⟨C, hc, hb⟩ := compact_graph L₀ hk
  have he : 0 < ε / 4 := by positivity
  obtain ⟨u, hu, huc, huK, hui, hus, hiu, heu⟩ :=
    hd L₀ (interior K) L isOpen_interior hl hlk F hL hF hz hi ht _ he
  obtain ⟨w, hw, hwc, hwk, hwz, hiw, hew⟩ :=
    native_inward_jet_density n (interior K) (tsupport u) isOpen_interior huc huK u
      (Subset.refl _) hu hui hus _ (div_pos he hc)
  obtain ⟨hig, heg⟩ := hb (w - u) (sub_support (hwk.trans interior_subset)
    (huK.trans interior_subset)) (hw.contDiffOn.sub hu) hiw
  have he' := heg.trans ((mul_comm _ _).trans_le ((le_div_iff₀ hc).mp hew))
  refine ⟨w, hw, hwc, (hwk.trans interior_subset).trans hko, hwz, ?_⟩
  apply combine_errors hig hiu he' heu
    ((graph_cont L₀ (hw.contDiffOn.sub hF)).aestronglyMeasurable hh.measurableSet)
    (graph_nonneg L₀ (w - F))
  filter_upwards [ae_restrict_mem hh.measurableSet] with z h
  exact graph_diff L₀ hw.contDiffAt (hu.contDiffAt (hh.mem_nhds h)) (hF.contDiffAt (hh.mem_nhds h))

end DifferentialGeometry.PDE.RicciFlow
end
