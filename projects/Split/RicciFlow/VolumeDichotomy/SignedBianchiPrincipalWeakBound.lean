/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalWeak

/-! # The §4 compact div C0 bound from natural first-order test estimates -/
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

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem bianchi_gap_weight_integrable
    (g : SmoothRiemannianMetric I M) (f a : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (μ : M → Fin 3 → ℝ) (ha : HasCompactSupport (a : M → ℝ))
    (hgap : ∀ x ∈ tsupport (a : M → ℝ), bianchiCenteredLowerGap g ν n w b x = μ x 1 - μ x 0)
    (φ : M → ℝ) (hφ : Continuous φ) (hs : Function.support φ ⊆ tsupport (a : M → ℝ)) :
    Integrable (fun x => gaussianWeight (f : M → ℝ) T x * (μ x 1 - μ x 0) * φ x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let C := bianchiCenteredLowerTensor g ν n w b
  have hnc : Continuous (fun x => normSq0S g x 2 (C x)) :=
    (inner0S_contMDiff g C C).continuous
  have hc : Continuous (fun x => gaussianWeight (f : M → ℝ) T x *
      bianchiCenteredLowerGap g ν n w b x * φ x) :=
    ((gaussianSmoothWeight f T).contMDiff.continuous.mul
      (continuous_const.mul hnc).sqrt).mul hφ
  have hs' : Function.support (fun x => gaussianWeight (f : M → ℝ) T x *
      bianchiCenteredLowerGap g ν n w b x * φ x) ⊆ tsupport (a : M → ℝ) := by
    intro x hx
    apply hs
    intro hz
    apply hx
    change gaussianWeight (f : M → ℝ) T x * bianchiCenteredLowerGap g ν n w b x * φ x = 0
    rw [hz, mul_zero]
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc
    (HasCompactSupport.of_support_subset_isCompact ha hs')
  apply hi.congr
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport (a : M → ℝ)
  · rw [hgap x hx]
  · have hzero : φ x = 0 := by
      by_contra hne
      exact hx (hs hne)
    simp only [hzero, mul_zero]

/-- Once the actual vector test satisfies natural value and derivative norm
bounds, its div C0 contribution has exactly the §4 scale. This is a consequence
of compact Gaussian testing, not a premise about the desired contraction. -/
theorem bianchi_principal_compact_divergence_bound_of_test_norms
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
        w x = μ x 2 ∧ b x = μ x 0 + μ x 1 ∧ μ x 0 ≤ μ x 1)
    (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hX : ∀ x ∈ tsupport (a : M → ℝ),
      Real.sqrt (g.inner x (X x) (X x)) ≤ K₀ * Real.sqrt (normGradSqFun g w x))
    (hDX : ∀ x ∈ tsupport (a : M → ℝ),
      Real.sqrt (normSq0S g x 2
        (metricNabla0S g (partialEval0SField (metricTensorField g) X) x)) ≤ K₁) :
    let C := bianchiCenteredLowerTensor g ν n w b
    let L := partialEval0SField (metricTensorField g) X
    |∫ x, a x * gaussianWeight (f : M → ℝ) T x *
      inner0S g x 1 (covDiv0SField g C x) (L x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      (K₀ + K₁) * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 1 - μ x 0) *
        (|a x| + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  dsimp only
  let N := metricNabla0S g (partialEval0SField (metricTensorField g) X)
  let G := gaussianWeight (f : M → ℝ) T
  let φ := fun x => |a x| * Real.sqrt (normSq0S g x 2 (N x)) +
    Real.sqrt (normGradSqFun g a x) * Real.sqrt (g.inner x (X x) (X x))
  let ψ := fun x => |a x| +
    Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x)
  have hgap (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      bianchiCenteredLowerGap g ν n w b x = μ x 1 - μ x 0 := by
    obtain ⟨basis,ho,hν,hn,hd,hw,hb,horder⟩ := hprincipal x hx
    exact bianchi_centered_lower_principal_gap g ν n w b x basis ho hν hn (μ x)
      hd hw hb horder
  have hn : Continuous (fun x => normSq0S g x 2 (N x)) := (inner0S_contMDiff g N N).continuous
  have hga := normGradSqFun_continuous g a.contMDiff
  have hgw := normGradSqFun_continuous g w.contMDiff
  have hxnorm := (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g X X).continuous
  have hφ : Continuous φ := (a.contMDiff.continuous.abs.mul hn.sqrt).add
    (hga.sqrt.mul hxnorm.sqrt)
  have hψ : Continuous ψ := a.contMDiff.continuous.abs.add (hga.sqrt.mul hgw.sqrt)
  have hzero (x : M) (hx : x ∉ tsupport (a : M → ℝ)) : φ x = 0 ∧ ψ x = 0 := by
    have hax : a x = 0 := by
      by_contra hne
      exact hx (subset_tsupport (a : M → ℝ) hne)
    have hgrad : gradFun g a x = 0 := by
      by_contra hne
      exact hx (support_gradFun_subset g (a : M → ℝ) hne)
    have hg : normGradSqFun g a x = 0 := by
      change g.inner x (gradFun g a x) (gradFun g a x) = 0
      rw [hgrad]
      simp only [map_zero]
    constructor <;> simp only [φ, ψ, hax, abs_zero, zero_mul, hg, Real.sqrt_zero, zero_add]
  have hφs : Function.support φ ⊆ tsupport (a : M → ℝ) := by
    intro x hx
    by_contra hxa
    exact hx (hzero x hxa).1
  have hψs : Function.support ψ ⊆ tsupport (a : M → ℝ) := by
    intro x hx
    by_contra hxa
    exact hx (hzero x hxa).2
  have hφi := bianchi_gap_weight_integrable g f a T ν n w b μ ha hgap φ hφ hφs
  have hψi := bianchi_gap_weight_integrable g f a T ν n w b μ ha hgap ψ hψ hψs
  have hpoint (x : M) : G x * (μ x 1 - μ x 0) * φ x ≤
      (K₀ + K₁) * (G x * (μ x 1 - μ x 0) * ψ x) := by
    by_cases hx : x ∈ tsupport (a : M → ℝ)
    · have hμ : 0 ≤ μ x 1 - μ x 0 := by
        obtain ⟨_,_,_,_,_,_,_,ho⟩ := hprincipal x hx
        exact sub_nonneg.mpr ho
      have hval : φ x ≤ (K₀ + K₁) * ψ x := by
        calc
          _ ≤ |a x| * K₁ + Real.sqrt (normGradSqFun g a x) *
              (K₀ * Real.sqrt (normGradSqFun g w x)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hDX x hx) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hX x hx) (Real.sqrt_nonneg _))
          _ ≤ _ := by
            change |a x| * K₁ + Real.sqrt (normGradSqFun g a x) *
              (K₀ * Real.sqrt (normGradSqFun g w x)) ≤
              (K₀ + K₁) * (|a x| + Real.sqrt (normGradSqFun g a x) *
                Real.sqrt (normGradSqFun g w x))
            have h0 := mul_nonneg hK₀ (abs_nonneg (a x))
            have h1 := mul_nonneg hK₁
              (mul_nonneg (Real.sqrt_nonneg (normGradSqFun g a x))
                (Real.sqrt_nonneg (normGradSqFun g w x)))
            nlinarith only [h0,h1]
      have hcoef : 0 ≤ G x * (μ x 1 - μ x 0) := mul_nonneg (Real.exp_pos _).le hμ
      exact (mul_le_mul_of_nonneg_left hval hcoef).trans_eq (by ring)
    · rw [(hzero x hx).1, (hzero x hx).2]
      simp only [mul_zero, le_refl]
  have hbound := bianchi_principal_compact_divergence_bound g f a T ν n X w b μ ha
    hregular hprincipal
  refine hbound.trans ?_
  have hmono := integral_mono hφi (hψi.const_mul (K₀ + K₁)) hpoint
  rw [integral_const_mul] at hmono
  exact hmono

end RicciFlow.VolumeDichotomy
