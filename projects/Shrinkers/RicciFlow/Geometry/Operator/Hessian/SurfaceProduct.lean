/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.EuclideanProduct
import RicciFlow.Geometry.Operator.Hessian.EuclideanProduct
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import RicciFlow.Geometry.Curvature.Bochner.Integral
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Hessian coercivity on a Euclidean product with a compact surface

Integrate on each compact surface before applying Fubini. This avoids assuming
joint integrability of a separate vertical Hessian density. The pointwise
disjoint-row estimate supplies exactly the coefficient needed for coercivity.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {V F K N ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [Fintype ι]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N] in
private theorem horizontal_smooth {u : V × N → ℝ}
    (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u) (a : V) :
    ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞
      (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (a, 0)) := by
  let Y : ContMDiffSection 𝓘(ℝ, V) V ∞ (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨fun _ => a, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  let Z : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) := 0
  exact mvfderiv_apply_contMDiff (𝓘(ℝ, V).prod J) u hu (productVectorField Y Z)

variable [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each compact surface slice, the horizontal derivative energies plus
`κ` times the vertical gradient energy are bounded by the full Hessian energy.
The measure is the actual surface Riemannian volume. -/
theorem integral_horizontal_gradient_add_curvature_vertical_le_hessian
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    {κ : ℝ} (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {u : V × N → ℝ} (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u)
    (B : OrthonormalBasis ι ℝ V) (x : V) :
    let g := (euclideanMetric (E := V)).prod h
    let ν := riemannianVolumeMeasure J N h
    (∑ i, ∫ y, normGradSqFun g
      (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)) (x, y) ∂ν) +
      κ * (∫ y, normGradSqFun h (fun z => u (x, z)) y ∂ν) ≤
        ∫ y, normSq0S g (x, y) 2 (hessTensorAt g u (x, y)) ∂ν := by
  classical
  let g := (euclideanMetric (E := V)).prod h
  let ν := riemannianVolumeMeasure J N h
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let D := fun i q => normGradSqFun g
    (fun r => mvfderiv (𝓘(ℝ, V).prod J) u r (B i, 0)) q
  let Hs := fun y => normSq0S h y 2 (hessTensorAt h (fun z => u (x, z)) y)
  let Ht := fun y => normSq0S g (x, y) 2 (hessTensorAt g u (x, y))
  have hus : ContMDiff J 𝓘(ℝ) ∞ (fun y => u (x, y)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have hD (i : ι) : Integrable (fun y => D i (x, y)) ν :=
    ((normGradSqFun_contMDiff g (horizontal_smooth hu (B i))).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hs : Integrable Hs ν :=
    (normSq_hessTensorAt_contMDiff h hus).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : Integrable Ht ν :=
    ((normSq_hessTensorAt_contMDiff g hu).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum : Integrable (fun y => ∑ i, D i (x, y)) ν :=
    integrable_finsetSum _ (fun i _ => hD i)
  have hp := integral_mono (hsum.add hs) ht
    (fun y => sum_horizontal_gradient_sq_add_vertical_hessian_le h hu B (x, y))
  simp only [Pi.add_apply] at hp
  rw [integral_add hsum hs, integral_finsetSum _ (fun i _ => hD i)] at hp
  have hb := curvature_mul_integral_gradient_le_integral_hessian_of_dim_two h hdim hRic hus
  have he : Hs = chartHessFrobeniusSq h (fun z => u (x, z)) := by
    funext y
    dsimp only [Hs]
    rw [← hessianSec_eq_hessTensorAt h hus y]
    exact hessSec_normSq h hus y
  change (∑ i, ∫ y, D i (x, y) ∂ν) +
    κ * (∫ y, normGradSqFun h (fun z => u (x, z)) y ∂ν) ≤ ∫ y, Ht y ∂ν
  have hb' : κ * (∫ y, normGradSqFun h (fun z => u (x, z)) y ∂ν) ≤
      ∫ y, Hs y ∂ν := by rw [he]; exact hb
  linarith only [hp, hb']

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- A product Poincare inequality and a compact surface Ricci lower bound imply
Hessian coercivity for smooth functions with zero horizontal derivative means.
Only the full gradient and Hessian energies are assumed integrable; finiteness
of the derivative component energies is derived from the pointwise product
identities. The Poincare input is a separate first-order functional inequality,
which must be supplied for the actual product measure in an application.

The surface measure is unnormalized Riemannian volume. A constant normalization
can be absorbed into the finite measure on the Euclidean factor. Positivity of
`κ` is needed only to use the resulting inequality as a coercive bound. -/
theorem integral_hessian_coercivity_of_product_poincare
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (μ : Measure V) [IsFiniteMeasure μ] {κ : ℝ}
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    (hP : ∀ f : V × N → ℝ, ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ f →
      MemLp f 2 (μ.prod (riemannianVolumeMeasure J N h)) →
      Integrable (normGradSqFun ((euclideanMetric (E := V)).prod h) f)
        (μ.prod (riemannianVolumeMeasure J N h)) →
      (∫ q, f q ∂μ.prod (riemannianVolumeMeasure J N h)) = 0 →
      κ * (∫ q, f q ^ 2 ∂μ.prod (riemannianVolumeMeasure J N h)) ≤
        ∫ q, normGradSqFun ((euclideanMetric (E := V)).prod h) f q
          ∂μ.prod (riemannianVolumeMeasure J N h))
    {u : V × N → ℝ} (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u)
    (B : OrthonormalBasis ι ℝ V)
    (hmean : ∀ i, (∫ q, mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)
      ∂μ.prod (riemannianVolumeMeasure J N h)) = 0)
    (hE : Integrable (normGradSqFun ((euclideanMetric (E := V)).prod h) u)
      (μ.prod (riemannianVolumeMeasure J N h)))
    (hH : Integrable (fun q => normSq0S ((euclideanMetric (E := V)).prod h) q 2
      (hessTensorAt ((euclideanMetric (E := V)).prod h) u q))
        (μ.prod (riemannianVolumeMeasure J N h))) :
    κ * (∫ q, normGradSqFun ((euclideanMetric (E := V)).prod h) u q
      ∂μ.prod (riemannianVolumeMeasure J N h)) ≤
        ∫ q, normSq0S ((euclideanMetric (E := V)).prod h) q 2
          (hessTensorAt ((euclideanMetric (E := V)).prod h) u q)
            ∂μ.prod (riemannianVolumeMeasure J N h) := by
  classical
  let g := (euclideanMetric (E := V)).prod h
  let ν := riemannianVolumeMeasure J N h
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let η := μ.prod ν
  let Fd := fun i q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)
  let D := fun i q => normGradSqFun g (Fd i) q
  let E := normGradSqFun g u
  let H := fun q => normSq0S g q 2 (hessTensorAt g u q)
  have hf (i : ι) : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ (Fd i) :=
    horizontal_smooth hu (B i)
  have hfb (i : ι) (q : V × N) : Fd i q ^ 2 ≤ E q := by
    have hsplit := normGradSq_euclidean_product_eq_sum_add h
      (hu.mdifferentiable (by simp) q) B
    have hsum : Fd i q ^ 2 ≤ ∑ j, Fd j q ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (Fd j q)) (Finset.mem_univ i)
    have hpos := normGradSqFun_nonneg h (fun y => u (q.1, y)) q.2
    change E q = (∑ j, Fd j q ^ 2) + _ at hsplit
    linarith only [hsplit, hsum, hpos]
  have hdb (i : ι) (q : V × N) : D i q ≤ H q := by
    have hp := sum_horizontal_gradient_sq_add_vertical_hessian_le h hu B q
    have hsum : D i q ≤ ∑ j, D j q :=
      Finset.single_le_sum (fun j _ => normGradSqFun_nonneg g (Fd j) q) (Finset.mem_univ i)
    have hpos := normSq0S_nonneg h q.2 2 (hessTensorAt h (fun y => u (q.1, y)) q.2)
    change (∑ j, D j q) + _ ≤ H q at hp
    linarith only [hp, hsum, hpos]
  have hFi (i : ι) : Integrable (fun q => Fd i q ^ 2) η :=
    hE.mono' ((hf i).continuous.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        change ‖Fd i q ^ 2‖ ≤ E q
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Fd i q))]
        exact hfb i q)
  have hDi (i : ι) : Integrable (D i) η :=
    hH.mono' (normGradSqFun_continuous g (hf i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        change ‖D i q‖ ≤ H q
        rw [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg g (Fd i) q)]
        exact hdb i q)
  have hPi (i : ι) : κ * (∫ q, Fd i q ^ 2 ∂η) ≤ ∫ q, D i q ∂η :=
    hP (Fd i) (hf i) ((memLp_two_iff_integrable_sq (hf i).continuous.aestronglyMeasurable).mpr
      (hFi i)) (hDi i) (hmean i)
  have hpoint (x : V) :
      κ * (∫ y, E (x, y) ∂ν) + (∑ i, ∫ y, D i (x, y) ∂ν) ≤
        κ * (∑ i, ∫ y, Fd i (x, y) ^ 2 ∂ν) + (∫ y, H (x, y) ∂ν) := by
    have hsmooth : ContMDiff J 𝓘(ℝ) ∞ (fun y => u (x, y)) :=
      hu.comp (contMDiff_const.prodMk contMDiff_id)
    have hFs (i : ι) : Integrable (fun y => Fd i (x, y) ^ 2) ν := by
      have hc : Continuous (fun y : N => Fd i (x, y) ^ 2) :=
        (((hf i).comp (contMDiff_const.prodMk contMDiff_id)).continuous.pow 2)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hVs : Integrable (normGradSqFun h (fun y => u (x, y))) ν :=
      (normGradSqFun_continuous h hsmooth).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (∫ y, E (x, y) ∂ν) = (∑ i, ∫ y, Fd i (x, y) ^ 2 ∂ν) +
        ∫ y, normGradSqFun h (fun z => u (x, z)) y ∂ν := by
      calc
        _ = ∫ y, (∑ i, Fd i (x, y) ^ 2) + normGradSqFun h (fun z => u (x, z)) y ∂ν := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => normGradSq_euclidean_product_eq_sum_add h
            (hu.mdifferentiable (by simp) (x, y)) B
        _ = _ := by
          rw [integral_add (integrable_finsetSum _ (fun i _ => hFs i)) hVs,
            integral_finsetSum _ (fun i _ => hFs i)]
    have hp := integral_horizontal_gradient_add_curvature_vertical_le_hessian h hdim hRic hu B x
    change (∑ i, ∫ y, D i (x, y) ∂ν) +
      κ * (∫ y, normGradSqFun h (fun z => u (x, z)) y ∂ν) ≤ ∫ y, H (x, y) ∂ν at hp
    rw [hsplit, mul_add]
    linarith only [hp]
  have hDs : Integrable (fun x => ∑ i, ∫ y, D i (x, y) ∂ν) μ :=
    integrable_finsetSum _ (fun i _ => (hDi i).integral_prod_left)
  have hFs : Integrable (fun x => ∑ i, ∫ y, Fd i (x, y) ^ 2 ∂ν) μ :=
    integrable_finsetSum _ (fun i _ => (hFi i).integral_prod_left)
  have hm := integral_mono ((hE.integral_prod_left.const_mul κ).add hDs)
    ((hFs.const_mul κ).add hH.integral_prod_left) hpoint
  simp only [Pi.add_apply] at hm
  rw [integral_add (hE.integral_prod_left.const_mul κ) hDs,
    integral_add (hFs.const_mul κ) hH.integral_prod_left,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => (hDi i).integral_prod_left),
    integral_finsetSum _ (fun i _ => (hFi i).integral_prod_left),
    ← integral_prod E hE, ← integral_prod H hH] at hm
  have hpd : (∑ i, ∫ x, ∫ y, D i (x, y) ∂ν ∂μ) = ∑ i, ∫ q, D i q ∂η :=
    Finset.sum_congr rfl (fun i _ => (integral_prod (D i) (hDi i)).symm)
  have hpf : (∑ i, ∫ x, ∫ y, Fd i (x, y) ^ 2 ∂ν ∂μ) = ∑ i, ∫ q, Fd i q ^ 2 ∂η :=
    Finset.sum_congr rfl (fun i _ => (integral_prod (fun q => Fd i q ^ 2) (hFi i)).symm)
  rw [hpd, hpf] at hm
  have hpsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hPi i)
  rw [← Finset.mul_sum] at hpsum
  change κ * (∫ q, E q ∂η) ≤ ∫ q, H q ∂η
  linarith only [hm, hpsum]

end DifferentialGeometry.Geometry.Operator
