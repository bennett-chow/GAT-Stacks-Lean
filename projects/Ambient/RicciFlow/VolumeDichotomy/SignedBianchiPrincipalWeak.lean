/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner

/-! # Compact div C0 estimate with the genuine lower eigenvalue gap -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem bianchi_cutoff_zero_outside
    (g : SmoothRiemannianMetric I M) (a : C^∞⟮I, M; ℝ⟯) (x : M)
    (hx : x ∉ tsupport (a : M → ℝ)) : a x = 0 ∧ gradFun g a x = 0 := by
  constructor
  · by_contra ha
    exact hx (subset_tsupport (a : M → ℝ) ha)
  · by_contra hg
    exact hx (support_gradFun_subset g (a : M → ℝ) hg)

/-- The actual compact div C0 contribution is controlled by the genuine
ordered lower gap and only first derivatives of the scalar/vector tests.
Pointwise principal frames may vary arbitrarily; no smooth eigenbasis and
no lower simplicity are assumed, and compactness supplies integrability. -/
theorem bianchi_principal_compact_divergence_bound
    (g : SmoothRiemannianMetric I M) (f a : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (ν n X : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (μ : M → Fin 3 → ℝ) (ha : HasCompactSupport (a : M → ℝ))
    (hregular : ∀ x ∈ tsupport (a : M → ℝ),
      0 < normGradSqFun g f x ∧ ν x = potentialUnitNormal g f x)
    (hprincipal : ∀ x ∈ tsupport (a : M → ℝ),
      ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace I x),
        (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
        basis 0 = ν x ∧ basis 3 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ x) ∧
        w x = μ x 2 ∧ b x = μ x 0 + μ x 1 ∧ μ x 0 ≤ μ x 1) :
    let C := bianchiCenteredLowerTensor g ν n w b
    let L := partialEval0SField (metricTensorField g) X
    let N := metricNabla0S g L
    |∫ x, a x * gaussianWeight (f : M → ℝ) T x *
      inner0S g x 1 (covDiv0SField g C x) (L x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 1 - μ x 0) *
        (|a x| * Real.sqrt (normSq0S g x 2 (N x)) +
          Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x)))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  dsimp only
  let C := bianchiCenteredLowerTensor g ν n w b
  let L := partialEval0SField (metricTensorField g) X
  let N := metricNabla0S g L
  let G := gaussianWeight (f : M → ℝ) T
  let A := fun x => a x * G x * inner0S g x 2 (N x) (C x)
  let B := fun x => G x * C x ![gradFun g a x,X x]
  let F := fun x => G x * (μ x 1 - μ x 0) *
    (|a x| * Real.sqrt (normSq0S g x 2 (N x)) +
      Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x)))
  let F₀ := fun x => G x * bianchiCenteredLowerGap g ν n w b x *
    (|a x| * Real.sqrt (normSq0S g x 2 (N x)) +
      Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x)))
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  have hnc : Continuous (fun x => normSq0S g x 2 (C x)) :=
    (inner0S_contMDiff g C C).continuous
  have hnn : Continuous (fun x => normSq0S g x 2 (N x)) :=
    (inner0S_contMDiff g N N).continuous
  have hgap : Continuous (bianchiCenteredLowerGap g ν n w b) :=
    (continuous_const.mul hnc).sqrt
  have hgn : Continuous (normGradSqFun g a) := normGradSqFun_continuous g a.contMDiff
  have hxn : Continuous (fun x => g.inner x (X x) (X x)) :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g X X).continuous
  have hF₀ : Continuous F₀ := (hG.mul hgap).mul
    ((a.contMDiff.continuous.abs.mul hnn.sqrt).add (hgn.sqrt.mul hxn.sqrt))
  have houtside (x : M) (hx : x ∉ tsupport (a : M → ℝ)) : F x = 0 ∧ F₀ x = 0 := by
    obtain ⟨hax,hgx⟩ := bianchi_cutoff_zero_outside g a x hx
    have hgrad : normGradSqFun g a x = 0 := by
      change g.inner x (gradFun g a x) (gradFun g a x) = 0
      rw [hgx]
      simp only [map_zero]
    constructor <;> simp only
      [F, F₀, hax, abs_zero, zero_mul, hgrad, Real.sqrt_zero, zero_add, mul_zero]
  have hFF₀ : F = F₀ := by
    funext x
    by_cases hx : x ∈ tsupport (a : M → ℝ)
    · obtain ⟨basis,ho,hν,hn,hd,hw,hb,horder⟩ := hprincipal x hx
      have hg := bianchi_centered_lower_principal_gap g ν n w b x basis ho hν hn (μ x)
        hd hw hb horder
      simp only [F, F₀, hg]
    · rw [(houtside x hx).1, (houtside x hx).2]
  have hFsupport : Function.support F₀ ⊆ tsupport (a : M → ℝ) := by
    intro x hx
    by_contra hxa
    exact hx (houtside x hxa).2
  have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hFF₀]
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hF₀
      (HasCompactSupport.of_support_subset_isCompact ha hFsupport)
  have hAc : Continuous A := (a.contMDiff.continuous.mul hG).mul
    (inner0S_contMDiff g N C).continuous
  have hAs : HasCompactSupport A := ha.mul_right.mul_right
  have hAi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hAc hAs
  let P : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g a,gradFun_contMDiff_total g a.contMDiff⟩
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => C y ![P y,X y]) := by
    have heval : (fun y => C y (fun i => (![P,X] : Fin 2 →
        SmoothTangentField (I := I) (M := M)) i y)) = fun y => C y ![P y,X y] := by
      funext y
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [← heval]
    intro y
    exact tensor0SField_eval_smooth_slots_contMDiffAt C ![P,X] y
  have hBc : Continuous B := hG.mul hscalar.continuous
  have hBs : Function.support B ⊆ tsupport (a : M → ℝ) := by
    intro x hx
    by_contra hxa
    obtain ⟨_,hg⟩ := bianchi_cutoff_zero_outside g a x hxa
    apply hx
    change G x * C x ![gradFun g a x,X x] = 0
    rw [hg]
    have hz : C x ![0,X x] = 0 := (C x).map_coord_zero (0 : Fin 2) rfl
    rw [hz, mul_zero]
  have hBi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hBc
    (HasCompactSupport.of_support_subset_isCompact ha hBs)
  have hgeom (x : M) (hx : a x ≠ 0) : 0 < normGradSqFun g f x ∧
      ν x = potentialUnitNormal g f x ∧ g.inner x (n x) (ν x) = 0 := by
    have hxa := subset_tsupport (a : M → ℝ) hx
    obtain ⟨basis,ho,hν,hn,_,_,_,_⟩ := hprincipal x hxa
    obtain ⟨hp,hνactual⟩ := hregular x hxa
    refine ⟨hp,hνactual,?_⟩
    rw [← hn, ← hν, ho]
    norm_num
  have hw := bianchi_centered_lower_gaussian_compact_testing g f a T ν n X w b ha hgeom
  change |∫ x, a x * G x * inner0S g x 1 (covDiv0SField g C x) (L x)
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤ ∫ x, F x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)
  change (∫ x, a x * G x * inner0S g x 1 (covDiv0SField g C x) (L x)
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) at hw
  have hpoint (x : M) : |A x + B x| ≤ F x := by
    by_cases hx : x ∈ tsupport (a : M → ℝ)
    · obtain ⟨basis,ho,hν,hn,hd,hw,hb,horder⟩ := hprincipal x hx
      have h := bianchi_principal_weak_density_bound g ν n X w b a x basis ho hν hn (μ x)
        hd hw hb horder
      have hpos : 0 ≤ G x := (Real.exp_pos _).le
      have heq : A x + B x = G x * (a x * inner0S g x 2 (N x) (C x) +
          C x ![gradFun g a x,X x]) := by dsimp [A, B]; ring
      rw [heq, abs_mul, abs_of_nonneg hpos]
      have ht : |a x * inner0S g x 2 (N x) (C x) + C x ![gradFun g a x,X x]| ≤
          (μ x 1 - μ x 0) * (|a x| * Real.sqrt (normSq0S g x 2 (N x)) +
            Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x))) := h
      simpa only [F, mul_assoc] using mul_le_mul_of_nonneg_left ht hpos
    · obtain ⟨hax,hgx⟩ := bianchi_cutoff_zero_outside g a x hx
      have hz : C x ![0,X x] = 0 := (C x).map_coord_zero (0 : Fin 2) rfl
      simp only [A, B, hax, zero_mul, hgx, hz, mul_zero, zero_add, abs_zero,
        (houtside x hx).1, le_refl]
  rw [hw]
  rw [show -(∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, (A + B) x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) by
        simp only [Pi.add_apply]
        rw [integral_add hAi hBi]
        ring, abs_neg]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hAi.add hBi).abs hFi hpoint)

end RicciFlow.VolumeDichotomy
