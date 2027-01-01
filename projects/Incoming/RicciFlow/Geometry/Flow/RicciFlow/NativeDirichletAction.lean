/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianGradient
import RicciFlow.Geometry.Operator.KahlerDirichletHessian
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-! # Canonical Hermitian heat action on regular sublevels -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The heat Hessian norm is exactly the physical J-averaged tensor norm.
The mixed Ricci contribution has a pointwise bound with this same norm. -/
def nativeDirichletActionContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g →
  ∀ (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M),
    let J := (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    let H := rowHermitianSquare g v x J
    let Rc := ricciBilinear g
    let R := metricScalarAt g x
    let d := ΔG g v x
    H = tensorSq g (hermitianHessian g v) x ∧
    ∀ z : ℝ, |z * (R * d - 2 * tensorPair g Rc (hessFun g v) x)| ≤
      d ^ 2 / 2 + H + z ^ 2 * (R ^ 2 / 2 + tensorSq g Rc x)

omit [SigmaCompactSpace M] in
private lemma heat_tensor_norm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : IsKahler g) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    rowHermitianSquare g v x (ComplexManifold.canonicalRealTangentJ x).toLinearMap =
      tensorSq g (hermitianHessian g v) x := by
  let J := ComplexManifold.canonicalRealTangentJ (E := E) x
  let D := (LeviCivita g).toFun (fun y => gradFun g v y) x
  let b := fun e => (2 : ℝ)⁻¹ • (D e - J (D (J e)))
  have h (e w : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (b e) w = hermitianHessian g v x e w := by
    rw [hermitianHessian_apply, hessFun_eq_cov_grad g v.contMDiff,
      hessFun_eq_cov_grad g v.contMDiff]
    change g.inner x ((2 : ℝ)⁻¹ • (D e - J (D (J e)))) w =
      (g.inner x (D e) w + g.inner x (D (J e)) (J w)) / 2
    rw [map_smul, smul_apply, smul_eq_mul, map_sub, sub_apply,
      CanonicalKahler.inner_canonicalJ g hg.1]
    ring
  let e := smoothOrthoFrameBasis g x
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [e, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  unfold rowHermitianSquare tensorSq tensorPair
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_self_eq_sum_sq_of_orthonormalBasis g x e he]
  change (∑ j, g.inner x (b (smoothOrthoFrame g x i x)) (e j) ^ 2) = _
  simp only [h, e, smoothOrthoFrameBasis_apply, pow_two]

private lemma mixed_cost (d R z p A H : ℝ) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hp : |p| ≤ Real.sqrt A * Real.sqrt H) :
    |z * (R * d - 2 * p)| ≤ d ^ 2 / 2 + H + z ^ 2 * (R ^ 2 / 2 + A) := by
  rw [mul_sub, mul_left_comm z 2 p]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul 2, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul z p]
  have hs : |z * (R * d)| ≤ d ^ 2 / 2 + z ^ 2 * (R ^ 2 / 2) :=
    abs_le.mpr ⟨by linarith only [sq_nonneg (d + z * R)],
      by linarith only [sq_nonneg (d - z * R)]⟩
  have h := sq_nonneg (|z| * Real.sqrt A - Real.sqrt H)
  rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt ha, Real.sq_sqrt hh] at h
  linarith only [h, hs, mul_le_mul_of_nonneg_left hp (abs_nonneg z)]

/-- Apply the physical Kähler projection before estimating the curvature error. -/
theorem native_dirichlet_action (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeDirichletActionContract g := by
  intro hg v x J H Rc R d
  have h : H = tensorSq g (hermitianHessian g v) x := heat_tensor_norm g hg v x
  refine ⟨h, ?_⟩
  intro z
  rw [h, (ricciContract g hg).2.1 v x]
  exact mixed_cost _ _ _ _ _ _ (tensorSq_nonneg g _ _) (tensorSq_nonneg g _ _)
    (abs_tensorPair_le g _ _ _)

end DifferentialGeometry.PDE.RicciFlow
end
