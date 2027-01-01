/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestNorm
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalWeakBound

/-! # The §4 div C0 estimate for the genuine horizontal vector test -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

/-- The manuscript's bound C∫(a c+|da|c|dw|) for the actual test
Z=(8w/(w-b/2))P0 grad w, from natural intermediate geometric norm bounds.
All curvature tensors, derivatives and Gaussian integration are genuine;
the pointwise lower eigenspaces may tie and need not admit a smooth basis. -/
theorem bianchi_horizontal_divergence_contribution_bound
    (g : SmoothRiemannianMetric I M) (f a : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯)
    (μ : M → Fin 3 → ℝ) (ha : HasCompactSupport (a : M → ℝ)) (hapos : ∀ x, 0 ≤ a x)
    (hregular : ∀ x ∈ tsupport (a : M → ℝ),
      0 < normGradSqFun g f x ∧ ν x = potentialUnitNormal g f x)
    (hprincipal : ∀ x ∈ tsupport (a : M → ℝ),
      ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace I x),
        (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
        basis 0 = ν x ∧ basis 3 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ x) ∧
        w x = μ x 2 ∧ b x = μ x 0 + μ x 1 ∧ μ x 0 ≤ μ x 1)
    (δ W₀ B₀ W₁ B₁ P₁ W₂ : ℝ) (hδ : 0 < δ)
    (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀) (hW₁ : 0 ≤ W₁) (hB₁ : 0 ≤ B₁)
    (hP₁ : 0 ≤ P₁) (hW₂ : 0 ≤ W₂)
    (hden : ∀ x ∈ tsupport (a : M → ℝ), δ ≤ w x - b x / 2)
    (hw : ∀ x ∈ tsupport (a : M → ℝ), |w x| ≤ W₀)
    (hb : ∀ x ∈ tsupport (a : M → ℝ), |b x| ≤ B₀)
    (hdw : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hdb : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hdP : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normSq0S g x 3
      (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P₁)
    (hHess : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normSq0S g x 2
      (metricNabla0S g (partialEval0SField (metricTensorField g)
        (bianchiTopGradient g w)) x)) ≤ W₂)
    (hα : ∀ x ∈ tsupport (a : M → ℝ),
      (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let Z := bianchiHorizontalTestField g ν n w α
    let C := bianchiCenteredLowerTensor g ν n w b
    let A₀ := 8 * W₀ / δ
    let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
    |∫ x, a x * gaussianWeight (f : M → ℝ) T x * inner0S g x 1
      (covDiv0SField g C x) (partialEval0SField (metricTensorField g) Z x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      (A₀ + 4 * (A₁ * W₁ + A₀ * (P₁ * W₁ + W₂))) *
        ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 1 - μ x 0) *
          (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  dsimp only
  let Z := bianchiHorizontalTestField g ν n w α
  let A₀ := 8 * W₀ / δ
  let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
  let K := 4 * (A₁ * W₁ + A₀ * (P₁ * W₁ + W₂))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hK : 0 ≤ K := by dsimp [K,A₀,A₁]; positivity
  have hZ (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      Real.sqrt (g.inner x (Z x) (Z x)) ≤ A₀ * Real.sqrt (normGradSqFun g w x) := by
    obtain ⟨basis,ho,hν,hn,_,_,_,_⟩ := hprincipal x hx
    have hνunit : g.inner x (ν x) (ν x) = 1 := by rw [← hν, ho]; simp
    have hnunit : g.inner x (n x) (n x) = 1 := by rw [← hn, ho]; simp
    have hνn : g.inner x (ν x) (n x) = 0 := by rw [← hν, ← hn, ho]; norm_num
    exact bianchiHorizontalTestField_norm_le g ν n w b α x hνunit hnunit hνn δ W₀
      hδ hW₀ (hden x hx) (hw x hx) (hα x hx)
  have hDZ (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      Real.sqrt (normSq0S g x 2
        (metricNabla0S g (partialEval0SField (metricTensorField g) Z) x)) ≤ K := by
    obtain ⟨basis,ho,hν,hn,_,_,_,_⟩ := hprincipal x hx
    exact bianchiHorizontalTestField_derivative_bound g ν n w b α x basis ho hν hn
      δ W₀ B₀ W₁ B₁ P₁ W₂ hδ hW₀ hB₀ (hden x hx) (hw x hx) (hb x hx)
      (hdw x hx) (hdb x hx) (hdP x hx) (hHess x hx) (hα x hx)
  have h := bianchi_principal_compact_divergence_bound_of_test_norms g f a T ν n Z w b μ ha
    hregular hprincipal A₀ K hA₀ hK hZ hDZ
  have habs (x : M) : |a x| = a x := abs_of_nonneg (hapos x)
  simp_rw [habs] at h
  exact h

end RicciFlow.VolumeDichotomy
