/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundBasic

/-! # A physical projector norm bound from the two actual unit-field jets -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem inner_unit_abs_le_tangent_norm (g : SmoothRiemannianMetric I M)
    (x : M) (W U : TangentSpace I x) (hU : g.inner x U U = 1) :
    |g.inner x W U| ≤ tangentMetricNorm g x W := by
  simpa only [hU, Real.sqrt_one, mul_one, tangentMetricNorm] using
    SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x W U

/-- Every unit component of the derivative costs twice the sum of the two
physical field-derivative norms. No frame jet is a hypothesis. -/
theorem lower_plane_covariant_component_bound
    (g : SmoothRiemannianMetric I M) (ν n : SmoothTangentField (I := I) (M := M))
    (x : M) (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (D U V : TangentSpace I x) (hU : g.inner x U U = 1) (hV : g.inner x V V = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hνD : tangentMetricNorm g x (metricCov g (fun y => ν y) x D) ≤ A)
    (hnD : tangentMetricNorm g x (metricCov g (fun y => n y) x D) ≤ B) :
    |metricNabla0S g (bianchiLowerPlaneTensor g ν n) x ![D,U,V]| ≤ 2*(A+B) := by
  have hνU : |g.inner x (ν x) U| ≤ 1 := by
    simpa only [tangentMetricNorm,hν,Real.sqrt_one] using
      inner_unit_abs_le_tangent_norm g x (ν x) U hU
  have hνV : |g.inner x (ν x) V| ≤ 1 := by
    simpa only [tangentMetricNorm,hν,Real.sqrt_one] using
      inner_unit_abs_le_tangent_norm g x (ν x) V hV
  have hnU : |g.inner x (n x) U| ≤ 1 := by
    simpa only [tangentMetricNorm,hn,Real.sqrt_one] using
      inner_unit_abs_le_tangent_norm g x (n x) U hU
  have hnV : |g.inner x (n x) V| ≤ 1 := by
    simpa only [tangentMetricNorm,hn,Real.sqrt_one] using
      inner_unit_abs_le_tangent_norm g x (n x) V hV
  have hνDU := (inner_unit_abs_le_tangent_norm g x _ U hU).trans hνD
  have hνDV := (inner_unit_abs_le_tangent_norm g x _ V hV).trans hνD
  have hnDU := (inner_unit_abs_le_tangent_norm g x _ U hU).trans hnD
  have hnDV := (inner_unit_abs_le_tangent_norm g x _ V hV).trans hnD
  have ha := mul_le_mul hνDU hνV (abs_nonneg _) hA
  have hb := mul_le_mul hνU hνDV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hc := mul_le_mul hnDU hnV (abs_nonneg _) hB
  have hd := mul_le_mul hnU hnDV (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [mul_one,one_mul,← abs_mul] at ha hb hc hd
  rw [lower_plane_covariant_apply,neg_mul]
  have ht₁ := abs_sub
    (-g.inner x (metricCov g (fun y => ν y) x D) U * g.inner x (ν x) V -
      g.inner x (ν x) U * g.inner x (metricCov g (fun y => ν y) x D) V -
      g.inner x (metricCov g (fun y => n y) x D) U * g.inner x (n x) V)
    (g.inner x (n x) U * g.inner x (metricCov g (fun y => n y) x D) V)
  have ht₂ := abs_sub
    (-g.inner x (metricCov g (fun y => ν y) x D) U * g.inner x (ν x) V -
      g.inner x (ν x) U * g.inner x (metricCov g (fun y => ν y) x D) V)
    (g.inner x (metricCov g (fun y => n y) x D) U * g.inner x (n x) V)
  have ht₃ := abs_sub
    (-g.inner x (metricCov g (fun y => ν y) x D) U * g.inner x (ν x) V)
    (g.inner x (ν x) U * g.inner x (metricCov g (fun y => ν y) x D) V)
  simp only [neg_mul,abs_neg] at ht₁ ht₂ ht₃
  linarith

/-- The actual Frobenius norm of ∇P in dimension four is uniformly bounded
once the two unit-field derivatives are controlled in every unit direction. -/
theorem lower_plane_covariant_norm_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hνD : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      tangentMetricNorm g x (metricCov g (fun y => ν y) x D) ≤ A)
    (hnD : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      tangentMetricNorm g x (metricCov g (fun y => n y) x D) ≤ B) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤
      16*(A+B) := by
  obtain ⟨b,_,ho⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x) hdim (ν x) hν
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at ho
  have hu (i : Fin 4) : g.inner x (b i) (b i) = 1 := by simpa using ho i i
  have hi := metricInverseInBasis_of_orthonormal g b ho
  have hb := sqrt_normSq0S_le_card_of_component_bound g x 3 b hi
    (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x) (2*(A+B)) (by positivity)
    (fun slots => by
      have hs : (fun i : Fin 3 => b (slots i)) = ![b (slots 0),b (slots 1),b (slots 2)] := by
        funext i
        fin_cases i <;> rfl
      change |metricNabla0S g (bianchiLowerPlaneTensor g ν n) x (fun i => b (slots i))| ≤ _
      rw [hs]
      exact lower_plane_covariant_component_bound g ν n x hν hn _ _ _ (hu _) (hu _)
        hA hB (hνD _ (hu _)) (hnD _ (hu _)))
  norm_num only [Fintype.card_fun,Fintype.card_fin, Nat.cast_ofNat] at hb
  nlinarith only [hb]

end RicciFlow.VolumeDichotomy
