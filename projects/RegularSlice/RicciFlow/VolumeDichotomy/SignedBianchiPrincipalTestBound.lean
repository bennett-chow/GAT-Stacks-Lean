/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestDerivative
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCoefficientNorm

/-! # First derivative of the exact horizontal test from natural Hessian data -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Natural first-order coefficient estimate for the exact test. The Hessian
input consists of actual covariant derivatives of the physical gradient;
there is no premise about div C0 and no arbitrary frame-second derivative. -/
theorem bianchiHorizontalTestField_derivative_bound_of_hessian_components
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x)
    (δ W₀ B₀ W₁ B₁ P₁ W₂ : ℝ) (hδ : 0 < δ) (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W₀) (hb : |b x| ≤ B₀)
    (hW₁ : Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hB₁ : Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hP₁ : Real.sqrt (normSq0S g x 3 (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P₁)
    (hW₂ : ∀ i j, |g.inner x
      (metricCov g (fun y => bianchiTopGradient g w y) x (basis i)) (basis j)| ≤ W₂)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let A₀ := 8 * W₀ / δ
    let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) (bianchiHorizontalTestField g ν n w α)) x)) ≤
        4 * (A₁ * W₁ + A₀ * (P₁ * W₁ + W₂)) := by
  dsimp only
  let A₀ := 8 * W₀ / δ
  let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
  let K := A₁ * W₁ + A₀ * (P₁ * W₁ + W₂)
  let P := bianchiLowerPlaneTensor g ν n
  let G := bianchiTopGradient g w
  let NZ := metricNabla0S g
    (partialEval0SField (metricTensorField g) (bianchiHorizontalTestField g ν n w α)) x
  have hW₁nn : 0 ≤ W₁ := (Real.sqrt_nonneg _).trans hW₁
  have hB₁nn : 0 ≤ B₁ := (Real.sqrt_nonneg _).trans hB₁
  have hP₁nn : 0 ≤ P₁ := (Real.sqrt_nonneg _).trans hP₁
  have hW₂nn : 0 ≤ W₂ := (abs_nonneg _).trans (hW₂ 0 0)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hunit (i : Fin 4) : g.inner x (basis i) (basis i) = 1 := by simpa using ho i i
  have hval : |α x| ≤ A₀ := bianchi_horizontal_coefficient_abs_le w b α x δ W₀
    hδ hW₀ hden hw hα
  have hdα (i : Fin 4) : |mvfderiv I α x (basis i)| ≤ A₁ :=
    bianchi_horizontal_coefficient_unit_derivative_bound g w b α x δ W₀ B₀ W₁ B₁
      hδ hW₀ hB₀ hden hw hb hW₁ hB₁ hα (basis i) (hunit i)
  have hPgrad (j : Fin 4) : |P x ![gradFun g w x,basis j]| ≤ W₁ := by
    rw [bianchiLowerPlaneTensor_adapted_last g ν n x basis ho hν hn]
    split_ifs
    · have h := (bianchi_unit_directional_derivative_le_gradient g w x (basis j)
        (hunit j)).trans hW₁
      rw [← inner_gradientFun g w x (basis j)] at h
      exact h
    · simpa only [abs_zero] using hW₁nn
  have hDP (i j : Fin 4) :
      |metricNabla0S g P x ![basis i,gradFun g w x,basis j]| ≤ P₁ * W₁ := by
    have h := abs_apply_le_norm0S g x 3 (metricNabla0S g P x)
      ![basis i,gradFun g w x,basis j]
    norm_num [Fin.prod_univ_succ, hunit] at h
    exact h.trans (mul_le_mul hP₁ hW₁ (Real.sqrt_nonneg _) hP₁nn)
  have hPH (i j : Fin 4) :
      |P x ![metricCov g (fun y => G y) x (basis i),basis j]| ≤ W₂ := by
    rw [bianchiLowerPlaneTensor_adapted_last g ν n x basis ho hν hn]
    split_ifs
    · exact hW₂ i j
    · simpa only [abs_zero] using hW₂nn
  choose F hF using fun i : Fin 4 => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)
  have hc (i j : Fin 4) : |NZ ![basis i,basis j]| ≤ K := by
    have h := bianchiHorizontalTestField_covector_derivative g ν n (F i) (F j) w α x
    simp only [hF] at h
    have hz : NZ ![basis i,basis j] =
        mvfderiv I α x (basis i) * P x ![gradFun g w x,basis j] +
        α x * (metricNabla0S g P x ![basis i,gradFun g w x,basis j] +
          P x ![metricCov g (fun y => G y) x (basis i),basis j]) := h
    rw [hz]
    have hsum := (abs_add_le
      (metricNabla0S g P x ![basis i,gradFun g w x,basis j])
      (P x ![metricCov g (fun y => G y) x (basis i),basis j])).trans
        (add_le_add (hDP i j) (hPH i j))
    calc
      _ ≤ |mvfderiv I α x (basis i)| * |P x ![gradFun g w x,basis j]| +
          |α x| * |metricNabla0S g P x ![basis i,gradFun g w x,basis j] +
            P x ![metricCov g (fun y => G y) x (basis i),basis j]| := by
        simpa only [abs_mul] using (abs_add_le
          (mvfderiv I α x (basis i) * P x ![gradFun g w x,basis j])
          (α x * (metricNabla0S g P x ![basis i,gradFun g w x,basis j] +
            P x ![metricCov g (fun y => G y) x (basis i),basis j])))
      _ ≤ A₁ * W₁ + A₀ * (P₁ * W₁ + W₂) := add_le_add
        (mul_le_mul (hdα i) (hPgrad j) (abs_nonneg _) hA₁)
        (mul_le_mul hval hsum (abs_nonneg _) hA₀)
  have hnz := sqrt_normSq0S_le_card_of_component_bound g x 2 basis
    (metricInverseInBasis_of_orthonormal g basis ho) NZ K hK (by
      intro slots
      change |NZ (fun a => basis (slots a))| ≤ K
      have hv : (fun a : Fin 2 => basis (slots a)) = ![basis (slots 0),basis (slots 1)] := by
        ext a
        fin_cases a <;> rfl
      rw [hv]
      exact hc (slots 0) (slots 1))
  norm_num at hnz
  exact hnz

end RicciFlow.VolumeDichotomy
