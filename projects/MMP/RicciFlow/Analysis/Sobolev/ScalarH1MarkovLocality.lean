/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1RelativeOperations

/-!
# Native scalar Markov contraction and strong locality

The canonical physical gradient vanishes on every scalar level. The literal
positive-part/radius-one truncation has the strict interior indicator gradient,
and the actual mixed energy is strongly local on measurable restrictions.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical physical gradient vanishes almost everywhere on every scalar level. -/
theorem scalarGlobalGradient_eq_zero_on_level (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (c : ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      scalarH1ToL2 g a x = c → (scalarGlobalGradient g a x : E) = 0 := by
  by_cases hc : c = 0
  · subst c
    exact scalarGlobalGradient_eq_zero_on_zero g a
  let k := Real.pi / c
  let F : ℝ → ℝ := fun t => Real.sin (k * t)
  have hF : ContDiff ℝ ∞ F := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hF0 : F 0 = 0 := by simp only [F, mul_zero, Real.sin_zero]
  have hd (t : ℝ) : deriv F t = Real.cos (k * t) * k :=
    by simpa only [F, id_eq, mul_one] using (((hasDerivAt_id t).const_mul k).sin).deriv
  have hK (t : ℝ) : |deriv F t| ≤ (⟨|k|, abs_nonneg k⟩ : ℝ≥0) := by
    rw [hd, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg k)).trans_eq
      (one_mul _)
  have hkc : k * c = Real.pi := div_mul_cancel₀ _ hc
  have hFc : F c = 0 := by simp only [F, hkc, Real.sin_pi]
  have hdc : deriv F c = -k := by rw [hd, hkc, Real.cos_pi, neg_one_mul]
  have hk : k ≠ 0 := div_ne_zero Real.pi_ne_zero hc
  obtain ⟨hp, b, hb, _, hg, _⟩ :=
    exists_scalarH1_smooth_comp g F hF hF0 ⟨|k|, abs_nonneg k⟩ hK a
  have hs : (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F (scalarH1ToL2 g a x)) := by
    rw [hb]
    exact hp.coeFn_toLp
  filter_upwards [hs, hg, scalarGlobalGradient_eq_zero_on_zero g b] with x hx hgrad hz
  intro hu
  have hb0 : scalarH1ToL2 g b x = 0 := by rw [hx, hu, hFc]
  have he := hgrad.symm.trans (hz hb0)
  rw [hu, hdc] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hk)

/-- The canonical unit Markov clamp is literally truncation of the positive part. -/
def scalarH1Markov (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 :=
  scalarH1Truncation g ⟨1, by norm_num⟩ (scalarH1PosPart g a)

/-- The actual scalar realization of the unit clamp. -/
theorem scalarH1Markov_scalar (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Markov g a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => min 1 (max 0 (scalarH1ToL2 g a x))) := by
  obtain ⟨hp, _, _, hs, _⟩ :=
    scalarH1Truncation_spec g ⟨1, by norm_num⟩ (scalarH1PosPart g a)
  have he : (fun x => scalarH1ToL2 g (scalarH1Markov g a) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarClip 1 (scalarH1ToL2 g (scalarH1PosPart g a) x)) := by
    change (fun x => scalarH1ToL2 g
      (scalarH1Truncation g ⟨1, by norm_num⟩ (scalarH1PosPart g a)) x) =ᵐ[_] _
    rw [hs]
    exact hp.coeFn_toLp
  filter_upwards [he, scalarH1PosPart_scalar g a] with x hc hp
  rw [hc, hp]
  change max (-1 : ℝ) (min 1 (max (scalarH1ToL2 g a x) 0)) = _
  rw [max_comm (scalarH1ToL2 g a x) 0]
  exact max_eq_right (by
    have : 0 ≤ min 1 (max 0 (scalarH1ToL2 g a x)) := le_min (by norm_num) (le_max_left _ _)
    linarith)

omit [Module.Finite ℝ E] in
private lemma clamp_vector (t : ℝ) (v : E) (hlevel : t = 1 → v = 0) :
    scalarClipCoeff 1 (max t 0) • (if 0 < t then v else 0) =
      if 0 < t ∧ t < 1 then v else 0 := by
  by_cases hp : 0 < t
  · simp only [hp, ite_true, max_eq_left hp.le, true_and]
    rcases lt_trichotomy t 1 with hl | he | hr
    · simp only [scalarClipCoeff, abs_of_pos hp, hl, ite_true, one_smul]
    · rw [hlevel he]
      simp only [smul_zero, ite_self]
    · simp only [scalarClipCoeff, abs_of_pos hp, not_lt.mpr hr.le, hr, ite_false,
        ite_true, zero_smul]
  · simp only [hp, ite_false, smul_zero, false_and]

/-- The unit clamp has the actual strict-interior indicator gradient,
including both threshold levels. -/
theorem scalarH1Markov_gradient (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1Markov g a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if 0 < scalarH1ToL2 g a x ∧ scalarH1ToL2 g a x < 1
        then (scalarGlobalGradient g a x : E) else 0) := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ :=
    scalarH1Truncation_spec g ⟨1, by norm_num⟩ (scalarH1PosPart g a)
  filter_upwards [hg, scalarH1PosPart_scalar g a, scalarH1PosPart_gradient g a,
    scalarGlobalGradient_eq_zero_on_level g a 1] with x hc hp hpg hlevel
  exact hc.trans ((congrArg₂ (fun (r : ℝ) (v : E) => r • v)
    (congrArg (scalarClipCoeff 1) hp) hpg).trans
      (clamp_vector (scalarH1ToL2 g a x) (scalarGlobalGradient g a x : E) hlevel))

/-- Actual physical energy is integrable and contracts under the unit clamp. -/
theorem scalarH1Markov_energy (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g (scalarH1Markov g a) x)
      (scalarGlobalGradient g (scalarH1Markov g a) x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g (scalarH1Markov g a) x)
      (scalarGlobalGradient g (scalarH1Markov g a) x) ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
        ∂riemannianVolumeMeasure I M g := by
  have hp := (scalarGlobalGradient_energy g (scalarH1Markov g a)).1
  have ha := (scalarGlobalGradient_energy g a).1
  refine ⟨hp, ha, integral_mono_ae hp ha ?_⟩
  filter_upwards [scalarH1Markov_gradient g a] with x hx
  change scalarGlobalGradient g (scalarH1Markov g a) x =
    (if 0 < scalarH1ToL2 g a x ∧ scalarH1ToL2 g a x < 1
      then scalarGlobalGradient g a x else 0 : TangentSpace I x) at hx
  rw [hx]
  split_ifs
  · exact le_rfl
  · simpa only [map_zero, zero_apply] using metric_inner_self_nonneg g x
      (scalarGlobalGradient g a x)

/-- Scalar L² norm contracts under the literal unit clamp. -/
theorem scalarH1Markov_scalar_norm_le (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g (scalarH1Markov g a)‖ ≤ ‖scalarH1ToL2 g a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [scalarH1Markov_scalar g a] with x hx
  rw [hx]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (le_min (by norm_num) (le_max_left 0 _))]
  exact (min_le_right _ _).trans (max_le (abs_nonneg _) (le_abs_self _))

/-- The unit clamp preserves the existing relative closed domain for every set. -/
theorem scalarH1Markov_mem_relative (g : SmoothRiemannianMetric I M)
    (U : Set M) (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U) :
    scalarH1Markov g a ∈ scalarRelativeFormDomain g U :=
  scalarH1Truncation_mem_relative g U ⟨1, by norm_num⟩ _
    (scalarH1Parts_mem_relative g U a ha).1

/-- Actual mixed gradient energy is strongly local on measurable restrictions. -/
theorem scalarGlobalGradient_strong_locality (g : SmoothRiemannianMetric I M)
    (A : Set M) (hA : MeasurableSet A) (a b : TensorH1Compl g 0 0) (c : ℝ)
    (ha : (fun x => scalarH1ToL2 g a x)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict Aᶜ] 0)
    (hb : (fun x => scalarH1ToL2 g b x)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict A] (fun _ => c)) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g) = 0 ∧
    ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = 0 := by
  have hai := (ae_restrict_iff' hA.compl).mp ha
  have hbi := (ae_restrict_iff' hA).mp hb
  have he : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      =ᵐ[riemannianVolumeMeasure I M g] 0 := by
    filter_upwards [hai, hbi, scalarGlobalGradient_eq_zero_on_zero g a,
      scalarGlobalGradient_eq_zero_on_level g b c] with x hax hbx haz hbz
    by_cases hx : x ∈ A
    · have hz := hbz (hbx hx)
      change scalarGlobalGradient g b x = (0 : TangentSpace I x) at hz
      simp only [hz, map_zero, Pi.zero_apply]
    · have hz := haz (hax hx)
      change scalarGlobalGradient g a x = (0 : TangentSpace I x) at hz
      simp only [hz, map_zero, Pi.zero_apply]
      rfl
  have hi : (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g) = 0 := by
    rw [integral_congr_ae he]
    simp only [Pi.zero_apply, integral_zero]
  refine ⟨(scalarGlobalGradient_pairing g a b).1, hi, ?_⟩
  rw [(scalarGlobalGradient_pairing g a b).2, hi, add_zero, sub_self]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
