/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.RegularLevel
import RicciFlow.Analysis.Manifold.Coarea.AdaptedChart
import DifferentialGeometry.Geometry.Operator.GradientPullback
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The two-scalar spatial coarea Jacobian

The differential of the actual scalar-level inclusion has range equal to the
kernel of that scalar's differential. Its induced gradient is therefore the
ambient orthogonal projection. The product of the two successive scalar
coarea factors is exactly the square root of the spatial two-gradient Gram
determinant, with coefficient one. No joint time/level measurability or
iterated coarea formula is asserted here.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tangent image of the actual regular scalar level is exactly the
kernel of the original scalar differential. -/
theorem mfderiv_regularLevelInclusion_range {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x : M // f x = s}) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (Subtype.val : {x : M // f x = s} → M) x).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, ℝ) f x.1).toLinearMap := by
  let := regularLevelChartedSpace hf s hreg
  let := regularLevelIsManifold hf s hreg
  let ι : {x : M // f x = s} → M := Subtype.val
  let L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ι x
  let df := mfderiv I 𝓘(ℝ, ℝ) f x.1
  have hι := (contMDiff_regularLevelInclusion hf s hreg).mdifferentiable (by simp) x
  have hcomp := mfderiv_comp x (hf.mdifferentiable (by simp) x.1) hι
  have hconst : f ∘ ι = fun _ : {x : M // f x = s} => s := funext fun z => z.2
  rw [hconst, mfderiv_const] at hcomp
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.ker df.toLinearMap := by
    rintro v ⟨w, rfl⟩
    change df (L w) = 0
    have hh := congrArg (fun A => A w) hcomp
    change 0 = df (L w) at hh
    exact hh.symm
  have hLdim : Module.finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    have hh := LinearMap.finrank_range_of_inj (f := L.toLinearMap)
      (mfderiv_regularLevelInclusion_injective hf s hreg x)
    change Module.finrank ℝ (LinearMap.range L.toLinearMap) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at hh
    simpa only [finrank_euclideanSpace_fin] using hh
  have hdfne : df.toLinearMap ≠ 0 := by
    intro hz
    exact hreg x.1 x.2 (ContinuousLinearMap.coe_injective hz)
  have hdfRange : LinearMap.range df.toLinearMap = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero hdfne
  have hdim : Module.finrank ℝ (TangentSpace I x.1) = n + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1
    exact finrank_euclideanSpace_fin
  have hkerdim : Module.finrank ℝ (LinearMap.ker df.toLinearMap) = n := by
    have hh := LinearMap.finrank_range_add_finrank_ker df.toLinearMap
    rw [hdfRange, finrank_top] at hh
    change Module.finrank ℝ ℝ + Module.finrank ℝ (LinearMap.ker df.toLinearMap) =
      Module.finrank ℝ (TangentSpace I x.1) at hh
    rw [Module.finrank_self, hdim] at hh
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hLdim.trans hkerdim.symm)

/-- The actual induced gradient of a second scalar on a regular first level
maps to its ambient orthogonal projection. -/
theorem mfderiv_gradient_regularLevel [T2Space M] (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x : M // f x = s}) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (Subtype.val : {x : M // f x = s} → M) x
      (gradientFun (regularLevelMetric g hf s hreg) (h ∘ Subtype.val) x) =
      gradientFun g h x.1 -
        (g.inner x.1 (gradientFun g f x.1) (gradientFun g h x.1) /
          g.inner x.1 (gradientFun g f x.1) (gradientFun g f x.1)) •
            gradientFun g f x.1 := by
  let := regularLevelChartedSpace hf s hreg
  let := regularLevelIsManifold hf s hreg
  let ι : {x : M // f x = s} → M := Subtype.val
  let L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ι x
  let df := mfderiv I 𝓘(ℝ, ℝ) f x.1
  let gL := regularLevelMetric g hf s hreg
  let U := gradientFun g f x.1
  let V := gradientFun g h x.1
  let W := V - (g.inner x.1 U V / g.inner x.1 U U) • U
  have hUU : 0 < g.inner x.1 U U := Real.sqrt_pos.mp
    ((metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x.1).mpr (hreg x.1 x.2))
  have hrange : LinearMap.range L.toLinearMap = LinearMap.ker df.toLinearMap :=
    mfderiv_regularLevelInclusion_range hf s hreg x
  have hzero (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
      g.inner x.1 U (L v) = 0 := by
    rw [inner_gradientFun]
    change df (L v) = 0
    have hm : L v ∈ LinearMap.range L.toLinearMap := ⟨v, rfl⟩
    rw [hrange] at hm
    exact hm
  have hWker : W ∈ LinearMap.ker df.toLinearMap := by
    change mvfderiv (I := I) f x.1 W = 0
    rw [← inner_gradientFun g f x.1 W]
    change g.inner x.1 U W = 0
    dsimp only [W]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp [hUU.ne']
    ring
  rw [← hrange] at hWker
  obtain ⟨v, hv⟩ := hWker
  change L v = W at hv
  have hgrad : gradientFun gL (h ∘ ι) x = v := by
    apply (metricFlatEquiv gL x).injective
    ext w
    rw [metricFlatEquiv_apply, metricFlatEquiv_apply, inner_gradientFun,
      mvfderiv_comp_apply x (hh.mdifferentiable (by simp) x.1)
        ((contMDiff_regularLevelInclusion hf s hreg).mdifferentiable (by simp) x) w]
    rw [← inner_gradientFun g h x.1 (L w)]
    change g.inner x.1 V (L w) = g.inner x.1 (L v) (L w)
    rw [hv]
    dsimp only [W]
    simp only [map_sub, sub_apply, map_smul,
      smul_apply, smul_eq_mul, hzero w, mul_zero, sub_zero]
  change L (gradientFun gL (h ∘ ι) x) = W
  rw [hgrad]
  exact hv

private theorem projection_gram_identity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, B u v = B v u)
    (u v : V) (hne : B u u ≠ 0) :
    B u u * B (v - (B u v / B u u) • u) (v - (B u v / B u u) • u) =
      B u u * B v v - B u v ^ 2 := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsymm v u]
  field_simp [hne]
  ring

/-- The exact spatial two-scalar Gram matrix, in the original metric. -/
def spatialTwoScalarGram (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![g.inner x (gradientFun g f x) (gradientFun g f x),
      g.inner x (gradientFun g f x) (gradientFun g h x);
     g.inner x (gradientFun g h x) (gradientFun g f x),
      g.inner x (gradientFun g h x) (gradientFun g h x)]

/-- The two successive actual scalar coarea factors equal the square root of
the ORIGINAL spatial Gram determinant. No Jacobian law is supplied as input. -/
theorem gradient_norm_mul_regularLevel_eq_sqrt_gram [T2Space M]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x : M // f x = s}) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    Real.sqrt (g.inner x.1 (gradientFun g f x.1) (gradientFun g f x.1)) *
      Real.sqrt ((regularLevelMetric g hf s hreg).inner x
        (gradientFun (regularLevelMetric g hf s hreg) (h ∘ Subtype.val) x)
        (gradientFun (regularLevelMetric g hf s hreg) (h ∘ Subtype.val) x)) =
      Real.sqrt (spatialTwoScalarGram g f h x.1).det := by
  let := regularLevelChartedSpace hf s hreg
  let := regularLevelIsManifold hf s hreg
  let gL := regularLevelMetric g hf s hreg
  let U := gradientFun g f x.1
  let V := gradientFun g h x.1
  let W := gradientFun gL (h ∘ Subtype.val) x
  have hUU : 0 < g.inner x.1 U U := Real.sqrt_pos.mp
    ((metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x.1).mpr (hreg x.1 x.2))
  have hp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (Subtype.val : {x : M // f x = s} → M) x W =
      V - (g.inner x.1 U V / g.inner x.1 U U) • U :=
    mfderiv_gradient_regularLevel g hf hh s hreg x
  have he : g.inner x.1 U U * gL.inner x W W = (spatialTwoScalarGram g f h x.1).det := by
    change g.inner x.1 U U *
      g.inner x.1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (Subtype.val : {x : M // f x = s} → M) x W)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (Subtype.val : {x : M // f x = s} → M) x W) = _
    simp only [hp]
    have hB := projection_gram_identity (g.inner x.1).toBilinForm (g.symm x.1) U V hUU.ne'
    dsimp only [U, V] at hB ⊢
    simpa only [ContinuousLinearMap.toBilinForm_apply, spatialTwoScalarGram,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one,
      g.symm x.1 (gradientFun g h x.1) (gradientFun g f x.1), pow_two] using hB
  rw [← Real.sqrt_mul hUU.le, he]

end RicciFlow.Analysis.Manifold.Coarea
