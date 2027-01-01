/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedParallelFieldAction

/-! # The actual orthogonal metric formula for the signed action -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [I.Boundaryless] [T2Space M] in
/-- Differentiate the genuine orbit map in its spatial and real directions. -/
theorem gradient_action_product_mfderiv
    (g : SmoothRiemannianMetric I M) (b : M → ℝ) (φ : ℝ → M → M)
    (sφ : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry φ))
    (curves : ∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g b))
    (Y : N → M) (sY : ContMDiff J I ∞ Y)
    (y : N) (a r : ℝ) (v : TangentSpace J y) :
    mfderiv (J.prod 𝓘(ℝ)) I (fun p : N × ℝ => φ p.2 (Y p.1)) (y,a) (v,r) =
      mfderiv I I (φ a) (Y y) (mfderiv J I Y y v) +
        r • gradientFun g b (φ a (Y y)) := by
  have ss : ContMDiff I I ∞ (φ a) :=
    sφ.comp (contMDiff_const.prodMk contMDiff_id)
  have sf : ContMDiff (J.prod 𝓘(ℝ)) I ∞
      (fun p : N × ℝ => φ p.2 (Y p.1)) :=
    sφ.comp (contMDiff_snd.prodMk (sY.comp contMDiff_fst))
  have split :
      mfderiv (J.prod 𝓘(ℝ)) I (fun p : N × ℝ => φ p.2 (Y p.1)) (y,a) (v,r) =
        mfderiv J I (fun z : N => φ a (Y z)) y v +
          mfderiv 𝓘(ℝ) I (fun c : ℝ => φ c (Y y)) a r :=
    mfderiv_prod_eq_add_apply ((sf (y,a)).mdifferentiableAt (by simp))
  refine split.trans ?_
  have hc := mfderiv_comp_apply y (ss.mdifferentiable (by simp) _)
    (sY.mdifferentiable (by simp) _) v
  have ht := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (φ a (Y y)) => L r)
    (curves (Y y) a).mfderiv
  change mfderiv 𝓘(ℝ) I (fun c : ℝ => φ c (Y y)) a r =
    r • gradientFun g b (φ a (Y y)) at ht
  exact congrArg₂ (fun U V : TangentSpace I (φ a (Y y)) => U+V) hc ht

/-- A smooth map into the actual zero level, transported by the complete
unit affine-gradient action, has the orthogonal product metric. The
transverse term is the actual derivative of that map, not an assumed metric. -/
theorem gradient_action_zero_level_product_inner
    (g : SmoothRiemannianMetric I M) (b : M → ℝ)
    (sb : ContMDiff I 𝓘(ℝ) ∞ b) (φ : ℝ → M → M)
    (sφ : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry φ))
    (atZero : ∀ x, φ 0 x = x)
    (curves : ∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g b))
    (height : ∀ a x, b (φ a x) = b x + a)
    (unit : ∀ x, normGradSqFun g b x = 1) (hess : ∀ x, hessTensorAt g b x = 0)
    (Y : N → M) (sY : ContMDiff J I ∞ Y) (level : ∀ y, b (Y y) = 0)
    (y : N) (a r q : ℝ) (v z : TangentSpace J y) :
    g.inner (φ a (Y y))
      (mfderiv (J.prod 𝓘(ℝ)) I (fun p : N × ℝ => φ p.2 (Y p.1)) (y,a) (v,r))
      (mfderiv (J.prod 𝓘(ℝ)) I (fun p : N × ℝ => φ p.2 (Y p.1)) (y,a) (z,q)) =
      g.inner (Y y) (mfderiv J I Y y v) (mfderiv J I Y y z) + r*q := by
  let A := fun u : TangentSpace J y =>
    mfderiv I I (φ a) (Y y) (mfderiv J I Y y u)
  let X := gradientFun g b (φ a (Y y))
  have ss : ContMDiff I I ∞ (φ a) :=
    sφ.comp (contMDiff_const.prodMk contMDiff_id)
  have sc : ContMDiff J I ∞ (fun z : N => φ a (Y z)) := ss.comp sY
  have cross (u : TangentSpace J y) : g.inner (φ a (Y y)) X (A u) = 0 := by
    have hc := _root_.mvfderiv_comp_apply (I := I) (I' := J)
      (f := fun z : N => φ a (Y z)) (g := b) y
      (sb.mdifferentiable (by simp) _) (sc.mdifferentiable (by simp) _) u
    have he : (b ∘ fun z : N => φ a (Y z)) = fun _ => a := by
      funext z
      simp only [Function.comp_apply, height, level, zero_add]
    rw [he, mvfderiv_const] at hc
    have hd : mfderiv J I (fun z : N => φ a (Y z)) y u = A u :=
      mfderiv_comp_apply y (ss.mdifferentiable (by simp) _) (sY.mdifferentiable (by simp) _) u
    have heval := congrArg
      (fun W : TangentSpace I (φ a (Y y)) => mvfderiv I b (φ a (Y y)) W) hd
    exact (inner_gradientFun g b _ (A u)).trans (hc.trans heval).symm
  have cross' (u : TangentSpace J y) : g.inner (φ a (Y y)) (A u) X = 0 := by
    rw [g.symm]
    exact cross u
  have un : g.inner (φ a (Y y)) X X = 1 := unit _
  have horizontal : g.inner (φ a (Y y)) (A v) (A z) =
      g.inner (Y y) (mfderiv J I Y y v) (mfderiv J I Y y z) :=
    complete_gradient_family_preserves_metric_of_hessian_zero
      g b sb φ atZero curves hess a (Y y) _ _
  have hd (u : TangentSpace J y) (s : ℝ) :
      mfderiv (J.prod 𝓘(ℝ)) I (fun p : N × ℝ => φ p.2 (Y p.1)) (y,a) (u,s) =
        A u + s • X := gradient_action_product_mfderiv g b φ sφ curves Y sY y a s u
  rw [hd,hd]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    cross, cross', un, horizontal]
  ring

end RicciFlow.VolumeDichotomy
