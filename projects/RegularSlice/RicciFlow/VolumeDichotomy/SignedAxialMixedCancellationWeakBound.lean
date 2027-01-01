/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationWeak
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest

/-! # A compact integrated bound for an invariant lower-block divergence -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The transfer bound depends on the actual C tensor norm and first
jet of the actual test Z, without a global eigenvector or derivative of C. -/
theorem axial_mixed_global_lower_gaussian_bound
    (g : SmoothRiemannianMetric I M) (f m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (Z : SmoothTangentField (I := I) (M := M))
    (hm : HasCompactSupport (m : M → ℝ))
    (hCf : ∀ x, m x ≠ 0 → C x ![gradFun g f x, Z x] = 0) :
    let L := partialEval0SField (metricTensorField g) Z
    |∫ x, m x*gaussianWeight (f : M → ℝ) T x*covDiv0SField g C x ![Z x]
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, gaussianWeight (f : M → ℝ) T x*Real.sqrt (normSq0S g x 2 (C x))*
        (|m x| *Real.sqrt (normSq0S g x 2 (metricNabla0S g L x)) +
          Real.sqrt (normGradSqFun g m x)*Real.sqrt (g.inner x (Z x) (Z x)))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro L
  let G := fun x => gaussianWeight (f : M → ℝ) T x
  let N := metricNabla0S g L
  let A := fun x => m x*G x*inner0S g x 2 (N x) (C x)
  let B := fun x => G x*C x ![gradFun g m x, Z x]
  let F := fun x => G x*Real.sqrt (normSq0S g x 2 (C x))*
    (|m x| *Real.sqrt (normSq0S g x 2 (N x)) +
      Real.sqrt (normGradSqFun g m x)*Real.sqrt (g.inner x (Z x) (Z x)))
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  have hnc : Continuous (fun x => normSq0S g x 2 (C x)) :=
    (inner0S_contMDiff g C C).continuous
  have hnn : Continuous (fun x => normSq0S g x 2 (N x)) :=
    (inner0S_contMDiff g N N).continuous
  have hzn : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g Z Z).continuous
  have hFc : Continuous F := (hG.mul hnc.sqrt).mul
    ((m.contMDiff.continuous.abs.mul hnn.sqrt).add
      ((normGradSqFun_continuous g m.contMDiff).sqrt.mul hzn.sqrt))
  have hout x (hx : x ∉ tsupport (m : M → ℝ)) : m x = 0 ∧ gradFun g m x = 0 := by
    constructor
    · exact image_eq_zero_of_notMem_tsupport hx
    · by_contra hh
      exact hx (support_gradFun_subset g (m : M → ℝ) hh)
  have hFs : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact hm
    intro x hx
    by_contra hxm
    obtain ⟨hmx, hgm⟩ := hout x hxm
    have hn : normGradSqFun g m x = 0 := by
      change g.inner x (gradFun g m x) (gradFun g m x) = 0
      rw [hgm]
      simp only [map_zero]
    apply hx
    dsimp only [F]
    rw [hmx,hn]
    simp only [abs_zero,zero_mul,Real.sqrt_zero,zero_add,mul_zero]
  have hFi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hFc hFs
  have hAc : Continuous A := (m.contMDiff.continuous.mul hG).mul
    (inner0S_contMDiff g N C).continuous
  have hAi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hAc
    (show HasCompactSupport A from hm.mul_right.mul_right)
  let P : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g m, gradFun_contMDiff_total g m.contMDiff⟩
  have hscalar : ContMDiff I 𝓘(ℝ) ∞ (fun y => C y ![P y, Z y]) := by
    have heq : (fun y => C y (fun i => (![P, Z] : Fin 2 →
        SmoothTangentField (I := I) (M := M)) i y)) = fun y => C y ![P y, Z y] := by
      funext y
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [← heq]
    exact fun y => tensor0SField_eval_smooth_slots_contMDiffAt C ![P, Z] y
  have hBc : Continuous B := hG.mul hscalar.continuous
  have hBs : HasCompactSupport B := by
    apply HasCompactSupport.of_support_subset_isCompact hm
    intro x hx
    by_contra hxm
    have hz := (hout x hxm).2
    apply hx
    change G x*C x ![gradFun g m x, Z x] = 0
    rw [hz]
    have hz : C x ![0, Z x] = 0 := (C x).map_coord_zero (0 : Fin 2) rfl
    rw [hz, mul_zero]
  have hBi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hBc hBs
  have hp x : |A x+B x| ≤ F x := by
    have hi := abs_inner0S_le g x 2 (N x) (C x)
    have ho (i j) : g.inner x (smoothOrthoFrameBasis g x i)
        (smoothOrthoFrameBasis g x j) = if i = j then 1 else 0 := by
      simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
    have hD := abs_apply_le_sqrt_normSq0S g x 2 (smoothOrthoFrameBasis g x) ho
      (C x) ![gradFun g m x, Z x]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hD
    have hGp : 0 ≤ G x := (Real.exp_pos _).le
    have heq : A x+B x = G x*(m x*inner0S g x 2 (N x) (C x)+
        C x ![gradFun g m x, Z x]) := by dsimp [A, B]; ring
    rw [heq, abs_mul, abs_of_nonneg hGp]
    dsimp only [F]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hGp
    calc
      _ ≤ |m x| *|inner0S g x 2 (N x) (C x)|+|C x ![gradFun g m x, Z x]| := by
        simpa only [abs_mul] using abs_add_le
          (m x*inner0S g x 2 (N x) (C x)) (C x ![gradFun g m x, Z x])
      _ ≤ |m x| *(Real.sqrt (normSq0S g x 2 (N x))*Real.sqrt (normSq0S g x 2 (C x)))+
          Real.sqrt (normSq0S g x 2 (C x))*
            (Real.sqrt (normGradSqFun g m x)*Real.sqrt (g.inner x (Z x) (Z x))) :=
        add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hD
      _ = _ := by ring
  rw [axial_mixed_global_lower_gaussian_testing g f m T C Z hm hCf]
  change |-(∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
    ∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤ _
  rw [show -(∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -((∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        (∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g))) by ring,
    abs_neg, ← integral_add hAi hBi]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hAi.add hBi).abs hFi (ae_of_all _ hp))

end RicciFlow.VolumeDichotomy
