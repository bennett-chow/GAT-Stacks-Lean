/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyFlux

/-! # Spatial comparison for the logarithmic entropy tensor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- Remaining first-order covector after the full Green formula. -/
def nativeEntropyCorrection (g : Met) (ρ χ v : Sc) (q : ℝ) (x : M)
    (X : TangentSpace II x) : ℝ :=
  let B := nativeEntropyForm g v q
  let h := ρ * χ
  B x X (gradFun g h x) + h x * tensorDiv g B x X

/-- The trial-independent remainder, in the physical volume convention. -/
def nativeEntropyRemainder (g : Met) (ρ χ v : Sc) (q : ℝ) (x : M) : ℝ :=
  4 / ρ x * ∑ i : Fin (Module.finrank ℝ E),
    nativeEntropyCorrection g ρ χ v q x (smoothOrthoFrameBasis g x i) ^ 2

/-- The signed compact flux is kept until integration. -/
def nativeEntropyYoungContract (g : Met) : Prop :=
  ∀ (ρ χ v u : Sc) (q : ℝ), (∀ x, 0 < ρ x) → (∀ x, v x = q * Real.log (ρ x)) →
    let B := nativeEntropyForm g v q
    let h := ρ * χ
    let w := u - v
    ∀ x, χ x ∈ Icc (0 : ℝ) 1 →
      let D := gradFun g w x
      let F := g.inner x (raised g B x D) (gradFun g h x) +
        h x * (tensorDiv g B x D + tensorPair g B (hessFun g w) x)
      ∀ r : ℝ, 0 < r →
        r * (2 * (ρ x * (χ x * nativeEntropyCost g v q x))) + 4 * r * F ≤
          2 * r * (ρ x * nativeEntropyCost g u q x) +
            ρ x * nativeEntropyGradientCost g ρ u q x +
            r ^ 2 * nativeEntropyRemainder g ρ χ v q x

open private frame_orthonormal ortho_repr nablaBilinear_eq_totalNabla from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma correction_linear (g : Met) (ρ χ v : Sc) (q : ℝ) (x : M) :
    ∃ L : TangentSpace II x →ₗ[ℝ] ℝ, ∀ X, L X = nativeEntropyCorrection g ρ χ v q x X := by
  let B := nativeEntropyForm g v q
  let h := ρ * χ
  let e := smoothOrthoFrameBasis g x
  obtain ⟨A, hA⟩ := (native_entropy_flux g v q).2.2.1
  let T := totalNabla0SFun 2 (LeviCivita g) A x
  let R := fun i => (T.toContinuousLinearMap ![e i, e i, 0] 2).toLinearMap
  refine ⟨(B x).flip (gradFun g h x) + h x • ∑ i, R i, ?_⟩
  intro X
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  unfold nativeEntropyCorrection tensorDiv
  refine congrArg (fun a => B x X (gradFun g h x) + h x * a) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [nablaBilinear_eq_totalNabla g _ A hA]
  change T (Function.update ![e i, e i, 0] 2 X) = T ![e i, e i, X]
  congr 1
  ext j
  fin_cases j <;> rfl

private lemma scalar_young {p : ℝ} (hp : 0 < p) (r y z : ℝ) :
    4 * r * (y * z) ≤ p * y ^ 2 + r ^ 2 * (4 / p * z ^ 2) := by
  field_simp
  nlinarith only [sq_nonneg (p * y - 2 * r * z)]

omit [SigmaCompactSpace M] in
private lemma correction_bound (g : Met) (ρ χ v : Sc) (q : ℝ) (x : M)
    (hp : 0 < ρ x) (X : TangentSpace II x) (r : ℝ) :
    4 * r * nativeEntropyCorrection g ρ χ v q x X ≤
      ρ x * g.inner x X X + r ^ 2 * nativeEntropyRemainder g ρ χ v q x := by
  classical
  obtain ⟨L, hL⟩ := correction_linear g ρ χ v q x
  let e := smoothOrthoFrameBasis g x
  have hx : g.inner x X X = ∑ i, (e.repr X i) ^ 2 := by
    calc
      _ = g.inner x (∑ i, e.repr X i • e i) X := by rw [e.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, pow_two,
          ortho_repr g x e (frame_orthonormal g x)]
  have hl : L X = ∑ i, e.repr X i * L (e i) := by
    conv_lhs => rw [← e.sum_repr X]
    simp only [map_sum, map_smul, smul_eq_mul]
  unfold nativeEntropyRemainder
  simp only [← hL, hx, hl, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => scalar_young hp r _ _

omit [SigmaCompactSpace M] in
private lemma form_diff (g : Met) (u v : Sc) (q : ℝ) (x : M) (X Y : TangentSpace II x) :
    nativeEntropyForm g u q x X Y =
      nativeEntropyForm g v q x X Y + hessFun g (u - v : Sc) x X Y := by
  let w := u - v
  have h : (fun y => gradFun g u y) = (fun y => gradFun g v y) +
      (fun y => gradFun g w y) := by
    funext y
    change _ = gradFun g v y + gradFun g (fun z => u z - v z) y
    rw [Connection.gradFun_sub g (u.contMDiff.mdifferentiable (by simp) y)
      (v.contMDiff.mdifferentiable (by simp) y), add_sub_cancel]
  have hv := (gradG g v).contMDiff.mdifferentiable (by simp) x
  have hw := (gradG g w).contMDiff.mdifferentiable (by simp) x
  have he := (LeviCivita g).isCovariantDerivativeOnUniv.add hv hw
  have hh : hessFun g u x X Y = hessFun g v x X Y + hessFun g w x X Y := by
    rw [hessFun_eq_cov_grad g u.contMDiff, hessFun_eq_cov_grad g v.contMDiff,
      hessFun_eq_cov_grad g w.contMDiff, h]
    change g.inner x (LeviCivita g (⇑(gradG g v) + ⇑(gradG g w)) x X) Y = _
    rw [he]
    simp only [add_apply, map_add]
    rfl
  simp only [nativeEntropyForm, LinearMap.add_apply, LinearMap.sub_apply, hh]
  change _ = _ + hessFun g w x X Y
  ring

private lemma scalar_comparison {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (b w : ℝ) :
    c * (b * b) + 2 * c * (b * w) ≤ (b + w) * (b + w) := by
  nlinarith only [mul_nonneg hc.1 (sq_nonneg w),
    mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg (b + w))]

omit [SigmaCompactSpace M] in
private lemma form_bound (g : Met) (u v : Sc) (q : ℝ) (x : M)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    c * nativeEntropyCost g v q x +
      2 * c * tensorPair g (nativeEntropyForm g v q) (hessFun g (u - v : Sc)) x ≤
        nativeEntropyCost g u q x := by
  change c * tensorSq g (nativeEntropyForm g v q) x + _ ≤ tensorSq g (nativeEntropyForm g u q) x
  simp only [tensorSq, tensorPair, Finset.mul_sum, ← Finset.sum_add_distrib, form_diff g u v q x]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => scalar_comparison hc _ _

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trial_gradient (g : Met) (ρ v u : Sc) (q : ℝ) (hp : ∀ y, 0 < ρ y)
    (hv : ∀ y, v y = q * Real.log (ρ y)) (x : M) :
    let D := gradFun g (u - v : Sc) x
    g.inner x D D = nativeEntropyGradientCost g ρ u q x := by
  let l : Sc := ⟨fun y => Real.log (ρ y), fun y =>
    (Real.contDiffAt_log.mpr (hp y).ne').contMDiffAt.comp y (ρ.contMDiff y)⟩
  have he : (v : M → ℝ) = q • (l : M → ℝ) := funext hv
  have hd : gradFun g (u - v : Sc) x = gradFun g u x - q • gradFun g l x := by
    change gradFun g (fun y => u y - v y) x = _
    rw [Connection.gradFun_sub g (u.contMDiff.mdifferentiable (by simp) x)
      (v.contMDiff.mdifferentiable (by simp) x), he,
      Connection.gradFun_const_smul g q (l.contMDiff.mdifferentiable (by simp) x)]
  intro D
  unfold D
  rw [hd]
  rfl

private lemma collect_transfer {r p c b a j y l d : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hf : c * b + 2 * c * j ≤ a)
    (hy : 4 * r * d ≤ p * y + r ^ 2 * l) :
    r * (2 * (p * (c * b))) + 4 * r * (d + p * c * j) ≤
      2 * r * (p * a) + p * y + r ^ 2 * l := by
  linarith only [mul_le_mul_of_nonneg_left hf (mul_pos hr hp).le, hy]

omit [SigmaCompactSpace M] in
/-- Keep the compact divergence term on the left and measure
the remainder in physical volume, with no dependence on u. -/
theorem native_entropy_young (g : Met) : nativeEntropyYoungContract g := by
  intro ρ χ v u q hp hv B h w x hc D F r hr
  have hf : F = nativeEntropyCorrection g ρ χ v q x D +
      ρ x * χ x * tensorPair g B (hessFun g w) x := by
    unfold F
    rw [inner_raised, mul_add, ← add_assoc]
    rfl
  have hy := correction_bound g ρ χ v q x (hp x) D r
  have hd : g.inner x D D = nativeEntropyGradientCost g ρ u q x :=
    trial_gradient g ρ v u q hp hv x
  rw [hd] at hy
  rw [hf]
  exact collect_transfer hr (hp x) (form_bound g u v q x hc) hy

end DifferentialGeometry.PDE.RicciFlow
end
