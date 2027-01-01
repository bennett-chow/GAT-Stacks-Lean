/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1MarkovLocality
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier

/-! # Native positive excess above a nonzero smooth barrier -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma gradient_sub (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a - b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x - scalarGlobalGradient g b x : E)) := by
  filter_upwards [scalarGlobalGradient_add g a (-b), scalarGlobalGradient_smul g (-1) b]
    with x ha hb
  simp only [neg_one_smul] at hb
  simpa only [sub_eq_add_neg, hb] using ha

private lemma unit_scalar (t : ℝ) : max t 0 - min 1 (max 0 t) = max (t - 1) 0 := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_right ht]
    by_cases h1 : t ≤ 1
    · rw [min_eq_right h1, max_eq_right (sub_nonpos.mpr h1), sub_self]
    · rw [min_eq_left (le_of_not_ge h1), max_eq_left (sub_nonneg.mpr (le_of_not_ge h1))]
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp only [max_eq_right hn, max_eq_left hn, min_eq_right zero_le_one, sub_self,
      max_eq_right (by linarith : t - 1 ≤ 0)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma unit_gradient (t : ℝ) (v : E) (hv : t = 1 → v = 0) :
    (if 0 < t then v else 0) - (if 0 < t ∧ t < 1 then v else 0) =
      if 1 < t then v else 0 := by
  rcases lt_trichotomy t 1 with ht | ht | ht
  · by_cases hp : 0 < t
    · simp only [hp, ht, true_and, ite_true, not_lt.mpr ht.le, ite_false, sub_self]
    · simp only [hp, false_and, ite_false, not_lt.mpr ht.le, sub_self]
  · rw [hv ht]
    simp only [ite_self, sub_self]
  · have hp : 0 < t := zero_lt_one.trans ht
    simp only [hp, not_lt.mpr ht.le, true_and, ite_false, ite_true, sub_zero, ht]

private lemma unit_excess_spec (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    let b := scalarH1PosPart g a - scalarH1Markov g a
    (scalarH1ToL2 g b =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x - 1) 0)) ∧
    ((fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => if 1 < scalarH1ToL2 g a x then (scalarGlobalGradient g a x : E) else 0)) := by
  intro b
  constructor
  · change scalarH1ToL2 g (scalarH1PosPart g a - scalarH1Markov g a) =ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (scalarH1PosPart g a))
      (scalarH1ToL2 g (scalarH1Markov g a)), scalarH1PosPart_scalar g a,
      scalarH1Markov_scalar g a] with x hs hp hm
    rw [hs]
    change scalarH1ToL2 g (scalarH1PosPart g a) x -
      scalarH1ToL2 g (scalarH1Markov g a) x = _
    rw [hp, hm]
    exact unit_scalar _
  · filter_upwards [gradient_sub g (scalarH1PosPart g a) (scalarH1Markov g a),
      scalarH1PosPart_gradient g a, scalarH1Markov_gradient g a,
      scalarGlobalGradient_eq_zero_on_level g a 1] with x hs hp hm hl
    change (scalarGlobalGradient g (scalarH1PosPart g a - scalarH1Markov g a) x : E) = _
    rw [hs, hp, hm]
    exact unit_gradient _ _ hl

private lemma mul_ae (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb a) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * scalarH1ToL2 g a x) := by
  obtain ⟨h, he⟩ := scalarH1Mul_scalar g φ hφ A B hA hB ha hb a
  rw [he]
  exact h.coeFn_toLp

private lemma scaled_excess (p t : ℝ) (hp : 0 < p) :
    p * max (t - 1) 0 = max (p * t - p) 0 := by
  by_cases ht : 1 ≤ t
  · rw [max_eq_left (sub_nonneg.mpr ht), max_eq_left (by nlinarith : 0 ≤ p * t - p)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),
      max_eq_right (by nlinarith : p * t - p ≤ 0), mul_zero]

theorem exists_unique_scalarH1_positive_barrier_excess
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (hpos : ∀ x, 0 < φ x)
    (A B Ai Bi : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hai : ∀ x, |(φ x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => (φ y)⁻¹) x)
      (gradFun g (fun y => (φ y)⁻¹) x)) ≤ Bi)
    (a : TensorH1Compl g 0 0) :
    ∃! b : TensorH1Compl g 0 0,
      (scalarH1ToL2 g b =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => max (scalarH1ToL2 g a x - φ x) 0)) ∧
      ((fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => if φ x < scalarH1ToL2 g a x
          then (scalarGlobalGradient g a x - gradFun g φ x : E) else 0)) := by
  let hi := φ.contMDiff.inv₀ (fun x => (hpos x).ne')
  let L := scalarH1Mul g φ φ.contMDiff A B hA hB ha hb
  let Li := scalarH1Mul g (fun x => (φ x)⁻¹) hi Ai Bi hAi hBi hai hbi
  let v := Li a
  let e := scalarH1PosPart g v - scalarH1Markov g v
  let b := L e
  have hv := mul_ae g (fun x => (φ x)⁻¹) hi Ai Bi hAi hBi hai hbi a
  have hv' := mul_ae g φ φ.contMDiff A B hA hB ha hb v
  have he := unit_excess_spec g v
  have hbs := mul_ae g φ φ.contMDiff A B hA hB ha hb e
  have hinv : L v = a := by
    apply scalarH1ToL2_injective g
    apply Lp.ext
    filter_upwards [hv, hv'] with x hx hy
    rw [hy, hx, ← mul_assoc, mul_inv_cancel₀ (hpos x).ne', one_mul]
  have hvg := scalarH1Mul_gradient g φ φ.contMDiff A B hA hB ha hb v
  change (fun x => (scalarGlobalGradient g (L v) x : E)) =ᵐ[_] _ at hvg
  rw [hinv] at hvg
  have hbg := scalarH1Mul_gradient g φ φ.contMDiff A B hA hB ha hb e
  have hscalar : scalarH1ToL2 g b =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (scalarH1ToL2 g a x - φ x) 0) := by
    filter_upwards [hv, hbs, he.1] with x hx hy hz
    rw [hy, hz, scaled_excess _ _ (hpos x), hx, ← mul_assoc,
      mul_inv_cancel₀ (hpos x).ne', one_mul]
  refine ⟨b, ⟨hscalar, ?_⟩, ?_⟩
  · filter_upwards [hbg, hvg, hv, he.1, he.2] with x hbgx hvgx hvx hex hegx
    have hvval : φ x * scalarH1ToL2 g v x = scalarH1ToL2 g a x := by
      rw [hvx, ← mul_assoc, mul_inv_cancel₀ (hpos x).ne', one_mul]
    have hiff : φ x < scalarH1ToL2 g a x ↔ 1 < scalarH1ToL2 g v x := by
      rw [← hvval]
      constructor <;> intro ht <;> nlinarith only [hpos x, ht]
    let ga : E := scalarGlobalGradient g a x
    let gv : E := scalarGlobalGradient g v x
    let ge : E := scalarGlobalGradient g e x
    let gp : E := gradFun g φ x
    let gb : E := scalarGlobalGradient g (L e) x
    change gb = (if φ x < scalarH1ToL2 g a x then ga - gp else (0 : E))
    change gb = φ x • ge + scalarH1ToL2 g e x • gp at hbgx
    change ga = φ x • gv + scalarH1ToL2 g v x • gp at hvgx
    change ge = (if 1 < scalarH1ToL2 g v x then gv else 0) at hegx
    rw [hbgx, hex, hegx]
    by_cases ht : 1 < scalarH1ToL2 g v x
    · rw [ite_eq_left ht, ite_eq_left (hiff.mpr ht), max_eq_left (sub_nonneg.mpr ht.le), hvgx]
      rw [sub_smul, one_smul]
      abel
    · rw [ite_eq_right ht, ite_eq_right (not_iff_not.mpr hiff |>.mpr ht),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]
      simp only [smul_zero, zero_smul, add_zero]
  · intro d hd
    exact scalarH1ToL2_injective g (Lp.ext (hd.1.trans hscalar.symm))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
