/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CommonUnitGradient
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Rigidity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # A common harmonic unit coordinate produces one common parallel normal -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- One actual harmonic unit-gradient coordinate on a Ricci-nonnegative flow
produces a common smooth unit parallel section with a common metric dual.
No time regularity of its gradient is assumed. -/
theorem exists_common_parallel_unit_normal_of_harmonic_unit_coordinate
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ t ∈ T, ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (g t) x v v)
    (b : C^∞⟮I, M; ℝ⟯) (t₀ : ℝ) (ht₀ : t₀ ∈ T)
    (hlap : ∀ t ∈ T, ∀ x, laplacian (LeviCivita (g t)) (g t) b x = 0)
    (hunit : ∀ t ∈ T, ∀ x,
      (g t).inner x (gradientFun (g t) b x) (gradientFun (g t) b x) = 1) :
    ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ x, (g t₀).inner x (V x) (V x) = 1) ∧
      (∀ t ∈ T, ∀ x, (LeviCivita (g t)).toFun V x = 0) ∧
      (∀ t ∈ T, ∀ x v, (g t).inner x (V x) v = (g t₀).inner x (V x) v) ∧
      ∀ t ∈ T, ∀ x, V x = gradientFun (g t) b x := by
  let V : Cₛ^∞⟮I; E, TangentSpace I⟯ := gradG (g t₀) b
  have heq (t : ℝ) (ht : t ∈ T) (x : M) : V x = gradientFun (g t) b x := by
    change gradientFun (g t₀) b x = gradientFun (g t) b x
    exact gradientFun_time_eq_of_nonneg_ricci hg hT hRic b hunit ht₀ ht x
  refine ⟨V,fun x => ?_,?_,?_,heq⟩
  · change (g t₀).inner x (gradientFun (g t₀) b x) (gradientFun (g t₀) b x) = 1
    exact hunit t₀ ht₀ x
  · intro t ht x
    have hfun : (V : (x : M) → TangentSpace I x) = gradientFun (g t) b :=
      funext (heq t ht)
    rw [hfun]
    apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
      (g t) b.contMDiff x (c := 1)
    · exact Filter.Eventually.of_forall (fun y => by
        simpa only [normGradSqFun_def,gradient_eq_gradFun] using hunit t ht y)
    · exact Filter.Eventually.of_forall (fun y =>
        (laplacian_levi_eq (g t) b.contMDiff y).symm.trans (hlap t ht y))
    · exact hRic t ht x _
  · intro t ht x v
    calc
      (g t).inner x (V x) v = (g t).inner x (gradientFun (g t) b x) v :=
        congrArg (fun w : TangentSpace I x => (g t).inner x w v) (heq t ht x)
      _ = (g t₀).inner x (gradientFun (g t₀) b x) v :=
        (inner_gradientFun (g t) b x v).trans (inner_gradientFun (g t₀) b x v).symm
      _ = (g t₀).inner x (V x) v := rfl
end RicciFlow.VolumeDichotomy
