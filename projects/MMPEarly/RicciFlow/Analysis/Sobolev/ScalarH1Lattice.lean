/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1AbsoluteValue
import RicciFlow.Analysis.Sobolev.ScalarH1Locality

/-!
# Lattice operations in the native scalar H¹ completion

The canonical absolute scalar class and zero-level locality produce sharp
positive/negative-part gradients and exact physical energy splitting.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma exists_abs_raw (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ∃ r : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g r x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => |scalarH1ToL2 g a x|) ∧
      (fun x => (scalarGlobalGradient g r x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  obtain ⟨hf, r, _, _, hr, _, hg, _⟩ := (exists_scalarH1_abs g a).2
  refine ⟨r, ?_, hg⟩
  rw [hr]
  exact hf.coeFn_toLp

private def absElement (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :=
  Classical.choose (exists_abs_raw g a)

private lemma absElement_spec (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (absElement g a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => |scalarH1ToL2 g a x|) ∧
    (fun x => (scalarGlobalGradient g (absElement g a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) :=
  Classical.choose_spec (exists_abs_raw g a)

/-- The positive part in the existing native scalar H¹ completion. -/
def scalarH1PosPart (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 := (1 / 2 : ℝ) • (a + absElement g a)

/-- The nonnegative negative part in the existing native scalar H¹ completion. -/
def scalarH1NegPart (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 := (1 / 2 : ℝ) • (absElement g a - a)

/-- The maximum of two actual native scalar H¹ elements. -/
def scalarH1Max (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 := b + scalarH1PosPart g (a - b)

/-- The minimum of two actual native scalar H¹ elements. -/
def scalarH1Min (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 := a - scalarH1PosPart g (a - b)

private lemma raw_add (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (a + b) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x + scalarH1ToL2 g b x) := by
  rw [map_add]
  exact Lp.coeFn_add _ _

private lemma raw_sub (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (a - b) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x - scalarH1ToL2 g b x) := by
  rw [map_sub]
  exact Lp.coeFn_sub _ _

private lemma raw_smul (g : SmoothRiemannianMetric I M) (c : ℝ) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (c • a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => c * scalarH1ToL2 g a x) := by
  rw [map_smul]
  exact Lp.coeFn_smul _ _

private lemma gradient_sub (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a - b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x - scalarGlobalGradient g b x : E)) := by
  filter_upwards [scalarGlobalGradient_add g a (-b), scalarGlobalGradient_smul g (-1) b]
    with x ha hb
  simp only [neg_one_smul] at hb
  simpa only [sub_eq_add_neg, hb] using ha

private lemma native_eq_of_ae (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0)
    (h : (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g b x)) : a = b :=
  scalarH1ToL2_injective g (Lp.ext h)

/-- The positive part realizes exactly the scalar maximum with zero. -/
theorem scalarH1PosPart_scalar (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1PosPart g a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x) 0) := by
  filter_upwards [raw_smul g (1 / 2) (a + absElement g a), raw_add g a (absElement g a),
    (absElement_spec g a).1] with x hs ha habs
  change scalarH1ToL2 g ((1 / 2 : ℝ) • (a + absElement g a)) x = _
  rw [hs, ha, habs]
  by_cases h : 0 ≤ scalarH1ToL2 g a x
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_lt (lt_of_not_ge h))]; ring

/-- The negative part realizes exactly the scalar maximum of the negative input with zero. -/
theorem scalarH1NegPart_scalar (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1NegPart g a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (-scalarH1ToL2 g a x) 0) := by
  filter_upwards [raw_smul g (1 / 2) (absElement g a - a), raw_sub g (absElement g a) a,
    (absElement_spec g a).1] with x hs ha habs
  change scalarH1ToL2 g ((1 / 2 : ℝ) • (absElement g a - a)) x = _
  rw [hs, ha, habs]
  by_cases h : 0 ≤ scalarH1ToL2 g a x
  · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [abs_of_neg (lt_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]; ring

/-- The positive-part gradient uses the strict positive set, including the zero-level case. -/
theorem scalarH1PosPart_gradient (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1PosPart g a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if 0 < scalarH1ToL2 g a x then (scalarGlobalGradient g a x : E) else 0) := by
  filter_upwards [scalarGlobalGradient_smul g (1 / 2) (a + absElement g a),
    scalarGlobalGradient_add g a (absElement g a), (absElement_spec g a).2,
    scalarGlobalGradient_eq_zero_on_zero g a] with x hs ha habs hz
  change scalarGlobalGradient g ((1 / 2 : ℝ) • (a + absElement g a)) x =
    (if 0 < scalarH1ToL2 g a x then scalarGlobalGradient g a x else 0 : TangentSpace I x)
  rw [hs, ha, habs]
  rcases lt_trichotomy (scalarH1ToL2 g a x) 0 with hn | he | hp
  · simp only [Real.sign_of_neg hn, neg_one_smul, add_neg_cancel, smul_zero,
      ite_eq_right (not_lt.mpr hn.le)]
  · simp only [he, hz he, Real.sign_zero, smul_zero, add_zero, lt_self_iff_false, ite_false]
  · simp only [Real.sign_of_pos hp, one_smul, ite_eq_left hp, ← two_smul ℝ,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- The nonnegative negative-part gradient is minus the input gradient
on the strict negative set. -/
theorem scalarH1NegPart_gradient (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1NegPart g a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if scalarH1ToL2 g a x < 0 then -(scalarGlobalGradient g a x : E) else 0) := by
  filter_upwards [scalarGlobalGradient_smul g (1 / 2) (absElement g a - a),
    gradient_sub g (absElement g a) a, (absElement_spec g a).2,
    scalarGlobalGradient_eq_zero_on_zero g a] with x hs ha habs hz
  change scalarGlobalGradient g ((1 / 2 : ℝ) • (absElement g a - a)) x =
    (if scalarH1ToL2 g a x < 0 then -scalarGlobalGradient g a x else 0 : TangentSpace I x)
  rw [hs, ha, habs]
  rcases lt_trichotomy (scalarH1ToL2 g a x) 0 with hn | he | hp
  · simp only [Real.sign_of_neg hn, neg_one_smul, ite_eq_left hn, sub_eq_add_neg,
      ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  · simp only [he, hz he, Real.sign_zero, smul_zero, sub_self, lt_self_iff_false,
      ite_false]
  · simp only [Real.sign_of_pos hp, one_smul, sub_self, smul_zero,
      ite_eq_right (not_lt.mpr hp.le)]

/-- Positive and negative scalar parts are nonnegative and disjoint almost everywhere. -/
theorem scalarH1Parts_nonneg_disjoint (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (scalarH1PosPart g a) x ∧
      0 ≤ scalarH1ToL2 g (scalarH1NegPart g a) x ∧
      scalarH1ToL2 g (scalarH1PosPart g a) x * scalarH1ToL2 g (scalarH1NegPart g a) x = 0 := by
  filter_upwards [scalarH1PosPart_scalar g a, scalarH1NegPart_scalar g a] with x hp hn
  rw [hp, hn]
  refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
  by_cases h : 0 ≤ scalarH1ToL2 g a x
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_right (le_of_not_ge h), zero_mul]

/-- The native input is the difference of its nonnegative parts. -/
theorem scalarH1Parts_sub (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    a = scalarH1PosPart g a - scalarH1NegPart g a := by
  apply native_eq_of_ae g
  filter_upwards [raw_sub g (scalarH1PosPart g a) (scalarH1NegPart g a),
    scalarH1PosPart_scalar g a, scalarH1NegPart_scalar g a] with x hs hp hn
  rw [hs, hp, hn]
  by_cases h : 0 ≤ scalarH1ToL2 g a x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

/-- The physical gradients of the two parts have zero mixed pairing almost everywhere. -/
theorem scalarH1Parts_gradient_orthogonal (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      g.inner x (scalarGlobalGradient g (scalarH1PosPart g a) x)
        (scalarGlobalGradient g (scalarH1NegPart g a) x) = 0 := by
  filter_upwards [scalarH1PosPart_gradient g a, scalarH1NegPart_gradient g a] with x hp hn
  change scalarGlobalGradient g (scalarH1PosPart g a) x =
    (if 0 < scalarH1ToL2 g a x then scalarGlobalGradient g a x else 0 : TangentSpace I x) at hp
  change scalarGlobalGradient g (scalarH1NegPart g a) x =
    (if scalarH1ToL2 g a x < 0 then -scalarGlobalGradient g a x else 0 : TangentSpace I x) at hn
  rw [hp, hn]
  by_cases h : 0 < scalarH1ToL2 g a x
  · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), map_zero]
  · simp only [ite_eq_right h, map_zero]
    rfl

/-- The positive and negative parts are orthogonal in the actual native H¹ inner product. -/
theorem scalarH1Parts_inner (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ⟪scalarH1PosPart g a, scalarH1NegPart g a⟫_ℝ = 0 := by
  rw [(scalarGlobalGradient_pairing g _ _).2, L2.inner_def]
  have hscalar : (∫ x, ⟪scalarH1ToL2 g (scalarH1PosPart g a) x,
      scalarH1ToL2 g (scalarH1NegPart g a) x⟫_ℝ ∂riemannianVolumeMeasure I M g) = 0 := by
    have he : (fun x => ⟪scalarH1ToL2 g (scalarH1PosPart g a) x,
        scalarH1ToL2 g (scalarH1NegPart g a) x⟫_ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] 0 := by
      filter_upwards [scalarH1Parts_nonneg_disjoint g a] with x hx
      simpa only [RCLike.inner_apply, conj_trivial, Pi.zero_apply, mul_comm] using hx.2.2
    rw [integral_congr_ae he]; simp
  have hmetric : (∫ x, g.inner x (scalarGlobalGradient g (scalarH1PosPart g a) x)
      (scalarGlobalGradient g (scalarH1NegPart g a) x) ∂riemannianVolumeMeasure I M g) = 0 := by
    rw [integral_congr_ae (scalarH1Parts_gradient_orthogonal g a)]; simp
  rw [hscalar, hmetric, add_zero]

/-- The native squared norm splits exactly over the two nonnegative parts. -/
theorem scalarH1Parts_norm (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ‖a‖ ^ 2 = ‖scalarH1PosPart g a‖ ^ 2 + ‖scalarH1NegPart g a‖ ^ 2 := by
  calc
    ‖a‖ ^ 2 = ‖scalarH1PosPart g a - scalarH1NegPart g a‖ ^ 2 :=
      congrArg (fun x => ‖x‖ ^ 2) (scalarH1Parts_sub g a)
    _ = _ := by rw [norm_sub_sq_real, scalarH1Parts_inner, mul_zero, sub_zero]

/-- Both nonnegative parts contract the native H¹ norm. -/
theorem scalarH1Parts_norm_le (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ‖scalarH1PosPart g a‖ ≤ ‖a‖ ∧ ‖scalarH1NegPart g a‖ ≤ ‖a‖ := by
  have h := scalarH1Parts_norm g a
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖scalarH1NegPart g a‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖scalarH1PosPart g a‖]

/-- Actual part energies and mixed pairing are integrable; their energies split and contract. -/
theorem scalarH1Parts_energy (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let G := scalarGlobalGradient g
    let p := scalarH1PosPart g a
    let n := scalarH1NegPart g a
    let energy := fun b : TensorH1Compl g 0 0 => ∫ x, g.inner x (G b x) (G b x) ∂μ
    Integrable (fun x => g.inner x (G p x) (G p x)) μ ∧
    Integrable (fun x => g.inner x (G n x) (G n x)) μ ∧
    Integrable (fun x => g.inner x (G p x) (G n x)) μ ∧
    (∫ x, g.inner x (G p x) (G n x) ∂μ) = 0 ∧
    energy a = energy p + energy n ∧ energy p ≤ energy a ∧ energy n ≤ energy a := by
  dsimp only
  have hp := (scalarGlobalGradient_energy g (scalarH1PosPart g a)).1
  have hn := (scalarGlobalGradient_energy g (scalarH1NegPart g a)).1
  have hc := (scalarGlobalGradient_pairing g (scalarH1PosPart g a) (scalarH1NegPart g a)).1
  have he : (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g) =
      (∫ x, g.inner x (scalarGlobalGradient g (scalarH1PosPart g a) x)
        (scalarGlobalGradient g (scalarH1PosPart g a) x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (scalarGlobalGradient g (scalarH1NegPart g a) x)
        (scalarGlobalGradient g (scalarH1NegPart g a) x) ∂riemannianVolumeMeasure I M g := by
    rw [← integral_add hp hn]
    apply integral_congr_ae
    filter_upwards [scalarH1PosPart_gradient g a, scalarH1NegPart_gradient g a,
      scalarGlobalGradient_eq_zero_on_zero g a] with x hgp hgn hz
    change scalarGlobalGradient g (scalarH1PosPart g a) x =
      (if 0 < scalarH1ToL2 g a x then scalarGlobalGradient g a x else 0 : TangentSpace I x)
      at hgp
    change scalarGlobalGradient g (scalarH1NegPart g a) x =
      (if scalarH1ToL2 g a x < 0 then -scalarGlobalGradient g a x else 0 : TangentSpace I x)
      at hgn
    rw [hgp, hgn]
    rcases lt_trichotomy (scalarH1ToL2 g a x) 0 with h | h | h
    · simp only [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, map_zero,
        zero_add, map_neg, neg_apply, neg_neg]
    · simp only [h, hz h, lt_self_iff_false, ite_false, map_zero, add_zero]
    · simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), map_zero,
        add_zero]
  refine ⟨hp, hn, hc, ?_, he, ?_, ?_⟩
  · rw [integral_congr_ae (scalarH1Parts_gradient_orthogonal g a)]; simp
  · rw [he]
    exact le_add_of_nonneg_right (integral_nonneg (fun x => metric_inner_self_nonneg g x _))
  · rw [he]
    exact le_add_of_nonneg_left (integral_nonneg (fun x => metric_inner_self_nonneg g x _))

/-- The maximum realizes the exact scalar pointwise maximum. -/
theorem scalarH1Max_scalar (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Max g a b) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x) (scalarH1ToL2 g b x)) := by
  filter_upwards [raw_add g b (scalarH1PosPart g (a - b)), scalarH1PosPart_scalar g (a - b),
    raw_sub g a b] with x ha hp hs
  change scalarH1ToL2 g (b + scalarH1PosPart g (a - b)) x = _
  rw [ha, hp, hs]
  by_cases h : scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]; ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), max_eq_right (le_of_not_ge h),
      add_zero]

/-- The minimum realizes the exact scalar pointwise minimum. -/
theorem scalarH1Min_scalar (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1Min g a b) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => min (scalarH1ToL2 g a x) (scalarH1ToL2 g b x)) := by
  filter_upwards [raw_sub g a (scalarH1PosPart g (a - b)), scalarH1PosPart_scalar g (a - b),
    raw_sub g a b] with x ha hp hs
  change scalarH1ToL2 g (a - scalarH1PosPart g (a - b)) x = _
  rw [ha, hp, hs]
  by_cases h : scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), min_eq_left (le_of_not_ge h),
      sub_zero]

/-- The maximum gradient chooses the larger scalar branch, with the second branch on ties. -/
theorem scalarH1Max_gradient (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1Max g a b) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if scalarH1ToL2 g b x < scalarH1ToL2 g a x then
        (scalarGlobalGradient g a x : E) else (scalarGlobalGradient g b x : E)) := by
  filter_upwards [scalarGlobalGradient_add g b (scalarH1PosPart g (a - b)),
    scalarH1PosPart_gradient g (a - b), gradient_sub g a b, raw_sub g a b]
    with x ha hp hg hs
  change scalarGlobalGradient g (scalarH1PosPart g (a - b)) x =
    (if 0 < scalarH1ToL2 g (a - b) x then scalarGlobalGradient g (a - b) x else 0 :
      TangentSpace I x) at hp
  change scalarGlobalGradient g (b + scalarH1PosPart g (a - b)) x =
    (if scalarH1ToL2 g b x < scalarH1ToL2 g a x then scalarGlobalGradient g a x
      else scalarGlobalGradient g b x : TangentSpace I x)
  rw [ha, hp, hs, hg]
  by_cases h : scalarH1ToL2 g b x < scalarH1ToL2 g a x
  · simp only [ite_eq_left h, ite_eq_left (sub_pos.mpr h)]
    abel
  · simp only [ite_eq_right h, ite_eq_right (not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))),
      add_zero]

/-- The minimum gradient chooses the smaller scalar branch, with the first branch on ties. -/
theorem scalarH1Min_gradient (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1Min g a b) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if scalarH1ToL2 g b x < scalarH1ToL2 g a x then
        (scalarGlobalGradient g b x : E) else (scalarGlobalGradient g a x : E)) := by
  filter_upwards [gradient_sub g a (scalarH1PosPart g (a - b)),
    scalarH1PosPart_gradient g (a - b), gradient_sub g a b, raw_sub g a b]
    with x ha hp hg hs
  change scalarGlobalGradient g (scalarH1PosPart g (a - b)) x =
    (if 0 < scalarH1ToL2 g (a - b) x then scalarGlobalGradient g (a - b) x else 0 :
      TangentSpace I x) at hp
  change scalarGlobalGradient g (a - scalarH1PosPart g (a - b)) x =
    (if scalarH1ToL2 g b x < scalarH1ToL2 g a x then scalarGlobalGradient g b x
      else scalarGlobalGradient g a x : TangentSpace I x)
  rw [ha, hp, hs, hg]
  by_cases h : scalarH1ToL2 g b x < scalarH1ToL2 g a x
  · simp only [ite_eq_left h, ite_eq_left (sub_pos.mpr h)]
    abel
  · simp only [ite_eq_right h, ite_eq_right (not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))),
      sub_zero]

/-- The four scalar realizations uniquely determine the corresponding native lattice elements. -/
theorem scalarH1Lattice_unique (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    (∀ c, (fun x => scalarH1ToL2 g c x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x) (scalarH1ToL2 g b x)) → c = scalarH1Max g a b) ∧
    (∀ c, (fun x => scalarH1ToL2 g c x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => min (scalarH1ToL2 g a x) (scalarH1ToL2 g b x)) → c = scalarH1Min g a b) ∧
    (∀ c, (fun x => scalarH1ToL2 g c x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x) 0) → c = scalarH1PosPart g a) ∧
    (∀ c, (fun x => scalarH1ToL2 g c x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (-scalarH1ToL2 g a x) 0) → c = scalarH1NegPart g a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    exact native_eq_of_ae g c _ (hc.trans (scalarH1Max_scalar g a b).symm)
  · intro c hc
    exact native_eq_of_ae g c _ (hc.trans (scalarH1Min_scalar g a b).symm)
  · intro c hc
    exact native_eq_of_ae g c _ (hc.trans (scalarH1PosPart_scalar g a).symm)
  · intro c hc
    exact native_eq_of_ae g c _ (hc.trans (scalarH1NegPart_scalar g a).symm)

/-- Max and min sum to the original sum in the native completion. -/
theorem scalarH1Max_add_min (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) : scalarH1Max g a b + scalarH1Min g a b = a + b := by
  simp only [scalarH1Max, scalarH1Min]
  abel

/-- The parts are the literal half-sum and half-difference with the unique absolute scalar class. -/
theorem scalarH1Parts_formula (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ∃ r : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g r x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => |scalarH1ToL2 g a x|) ∧
      scalarH1PosPart g a = (1 / 2 : ℝ) • (a + r) ∧
      scalarH1NegPart g a = (1 / 2 : ℝ) • (r - a) :=
  ⟨absElement g a, (absElement_spec g a).1, rfl, rfl⟩

/-- Max/min physical energies and their mixed pairing are integrable,
with exact energy splitting. -/
theorem scalarH1Lattice_energy (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let G := scalarGlobalGradient g
    let p := scalarH1Max g a b
    let n := scalarH1Min g a b
    let energy := fun c : TensorH1Compl g 0 0 => ∫ x, g.inner x (G c x) (G c x) ∂μ
    Integrable (fun x => g.inner x (G p x) (G p x)) μ ∧
    Integrable (fun x => g.inner x (G n x) (G n x)) μ ∧
    Integrable (fun x => g.inner x (G p x) (G n x)) μ ∧
    energy p + energy n = energy a + energy b := by
  dsimp only
  have hp := (scalarGlobalGradient_energy g (scalarH1Max g a b)).1
  have hn := (scalarGlobalGradient_energy g (scalarH1Min g a b)).1
  have ha := (scalarGlobalGradient_energy g a).1
  have hb := (scalarGlobalGradient_energy g b).1
  refine ⟨hp, hn, (scalarGlobalGradient_pairing g _ _).1, ?_⟩
  rw [← integral_add hp hn, ← integral_add ha hb]
  apply integral_congr_ae
  filter_upwards [scalarH1Max_gradient g a b, scalarH1Min_gradient g a b] with x hmax hmin
  change scalarGlobalGradient g (scalarH1Max g a b) x =
    (if scalarH1ToL2 g b x < scalarH1ToL2 g a x then scalarGlobalGradient g a x
      else scalarGlobalGradient g b x : TangentSpace I x) at hmax
  change scalarGlobalGradient g (scalarH1Min g a b) x =
    (if scalarH1ToL2 g b x < scalarH1ToL2 g a x then scalarGlobalGradient g b x
      else scalarGlobalGradient g a x : TangentSpace I x) at hmin
  rw [hmax, hmin]
  split_ifs <;> ring

private lemma scalar_norm_sq (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g a‖ ^ 2 =
      ∫ x, (scalarH1ToL2 g a x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lattice_scalar_norm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g (scalarH1Max g a b)‖ ^ 2 +
      ‖scalarH1ToL2 g (scalarH1Min g a b)‖ ^ 2 =
      ‖scalarH1ToL2 g a‖ ^ 2 + ‖scalarH1ToL2 g b‖ ^ 2 := by
  simp_rw [scalar_norm_sq]
  rw [← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq,
    ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [scalarH1Max_scalar g a b, scalarH1Min_scalar g a b] with x hmax hmin
  rw [hmax, hmin]
  by_cases h : scalarH1ToL2 g b x ≤ scalarH1ToL2 g a x
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right (le_of_not_ge h), min_eq_left (le_of_not_ge h), add_comm]

/-- The full native squared norm, including its scalar L² contribution, splits over max and min. -/
theorem scalarH1Lattice_norm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    ‖scalarH1Max g a b‖ ^ 2 + ‖scalarH1Min g a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have he := (scalarH1Lattice_energy g a b).2.2.2
  have hs := lattice_scalar_norm g a b
  rw [(scalarGlobalGradient_energy g _).2.2, (scalarGlobalGradient_energy g _).2.2,
    (scalarGlobalGradient_energy g a).2.2, (scalarGlobalGradient_energy g b).2.2]
  linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
