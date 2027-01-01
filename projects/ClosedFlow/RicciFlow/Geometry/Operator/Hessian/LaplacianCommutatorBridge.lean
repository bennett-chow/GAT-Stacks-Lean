/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutator

/-!
# Bridges for the Hessian-Laplacian commutator

Pointwise tools for `totalNabla0SFun` along smooth vector fields whose covariant derivative
vanishes at the base point.
-/

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HessianEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Along slot fields whose covariant derivative vanishes at `x`, the total covariant
derivative is the plain derivative of the evaluated function. -/
theorem totalNabla0SFun_eq_mvfderiv_of_cov_zero {s : ℕ}
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (α : Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M)
    (W : ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞) (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (V : Fin s → ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞)
      (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (hV : ∀ q, (cov (fun y : M => V q y) x) (W x) = 0) :
    totalNabla0SFun s cov α x (Fin.cons (W x) (fun q => V q x)) =
      mvfderiv (I := 𝓘(ℝ, E)) (fun y : M => α y (fun q => V q y)) x (W x) := by
  rw [totalNabla0SFun_apply_section, nabla0SFun_eval_smooth_slots]
  have hzero : ∀ q : Fin s,
      α x (Function.update (fun b : Fin s => V b x) q
        ((cov (fun p : M => V q p) x) (W x))) = 0 := by
    intro q
    rw [hV q]
    exact (α x).map_update_zero _ q
  simp only [hzero, Finset.sum_const_zero, sub_zero]

/-- `covStep` is `totalNabla0SFun` for the Levi-Civita connection. -/
theorem covStep_apply_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℕ)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    covStep g s A x = totalNabla0SFun s (metricCov g) A x := rfl

omit [T2Space M] in
/-- Evaluating a smooth tensor field on smooth vector fields is differentiable. -/
theorem mdifferentiableAt_tensor0SField_eval {s : ℕ}
    (α : Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : Fin s → ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞)
      (TangentSpace 𝓘(ℝ, E) : M → Type _)) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : M => α y (fun q => V q y)) x := by
  have hEval := TensorMultilinear.contMDiffAt_section_apply
    (I := 𝓘(ℝ, E)) (M := M) (n := s) (x₀ := x)
    (T := fun y : M => α y) (α.contMDiff x)
    (v := fun a : Fin s => fun y => V a y)
    (hv := fun a => (V a).contMDiff.contMDiffAt)
  let h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
      (fun p : M => α p (fun a : Fin s => V a p)) x := hEval
  exact h.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Expansion of a vector in an orthonormal basis. -/
theorem eq_sum_inner_smul_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    v = ∑ l, g.inner x v (b l) • b l := by
  have hcoef : ∀ l, g.inner x v (b l) = b.repr v l := by
    intro l
    have h : g.inner x (∑ k, b.repr v k • b k) (b l) = b.repr v l := by
      rw [map_sum, sum_apply]
      simp only [map_smul, smul_apply, hON, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rwa [b.sum_repr] at h
  conv_lhs => rw [← b.sum_repr v]
  simp only [hcoef]

/-- The curvature vector `R(X, Y) W` realizing both `Rm13` and `Rm04` at a point. -/
theorem exists_metricCurvatureVector (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : M)
    (X Y W : TangentSpace 𝓘(ℝ, E) y) :
    ∃ Rv : TangentSpace 𝓘(ℝ, E) y,
      (∀ α : Tensor0SSpace 1 𝓘(ℝ, E) y,
        metricRm13 g y α (vec3 X Y W) = α (fun _ : Fin 1 => Rv)) ∧
      ∀ U : TangentSpace 𝓘(ℝ, E) y, metricRm04 g y (vec4 X Y W U) = g.inner y U Rv := by
  obtain ⟨Xs, hXs⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) y X
  obtain ⟨Ys, hYs⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) y Y
  obtain ⟨Ws, hWs⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) y W
  subst hXs hYs hWs
  refine ⟨connectionRiemannCurvatureField (metricCov g) (fun p : M => Xs p)
    (fun p : M => Ys p) (fun p : M => Ws p) y, ?_, ?_⟩
  · intro α
    have h := rm13Section_realizes (metricCov g) (metricCov_smooth g) Xs Ys Ws y α
    exact h.trans (cotangentToDual_apply _ _)
  · intro U
    obtain ⟨Us, hUs⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
      (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) y U
    subst hUs
    exact rm04Section_realizes g (metricCov g) (metricCov_smooth g) Xs Ys Ws Us y

/-- `Rm13` applied to `df` is `Rm04` with `∇f` in the last slot. -/
theorem metricRm13_duSec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (y : M) (X Y W : TangentSpace 𝓘(ℝ, E) y) :
    metricRm13 g y (duSec f hf y) (vec3 X Y W) =
      metricRm04 g y (vec4 X Y W (gradientFun g f y)) := by
  obtain ⟨Rv, h13, h04⟩ := exists_metricCurvatureVector g y X Y W
  rw [h13, h04, duSec_apply, differential1FormFun_apply_eq_mvfderiv, inner_gradientFun]

/-- `Rm13` in an orthonormal basis. -/
theorem metricRm13_eq_sum_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (α : Tensor0SSpace 1 𝓘(ℝ, E) x) (X Y W : TangentSpace 𝓘(ℝ, E) x) :
    metricRm13 g x α (vec3 X Y W) =
      ∑ l, metricRm04 g x (vec4 X Y W (b l)) * α (fun _ : Fin 1 => b l) := by
  obtain ⟨Rv, h13, h04⟩ := exists_metricCurvatureVector g x X Y W
  rw [h13]
  simp_rw [h04]
  have hRv := eq_sum_inner_smul_basis g b hON Rv
  calc α (fun _ : Fin 1 => Rv) = cotangentToDual α Rv := (cotangentToDual_apply _ _).symm
    _ = cotangentToDual α (∑ l, g.inner x Rv (b l) • b l) := by rw [← hRv]
    _ = ∑ l, g.inner x (b l) Rv * α (fun _ : Fin 1 => b l) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, cotangentToDual_apply, smul_eq_mul, g.symm x Rv (b l)]

/-- The Ricci identity for `df`, at every point: `∇_{u₁}h_{u₂u₃} - ∇_{u₂}h_{u₁u₃} =
-Rm(u₁, u₂, u₃, ∇f)`. -/
theorem covStep_hessianSec_ricci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (y : M) (u₁ u₂ u₃ : TangentSpace 𝓘(ℝ, E) y) :
    covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) y (vec3 u₁ u₂ u₃) -
        covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) y (vec3 u₂ u₁ u₃) =
      -metricRm04 g y (vec4 u₁ u₂ u₃ (gradientFun g f y)) := by
  set hS := hessianSec (metricCov g) (metricCov_smooth g) f hf with hS_def
  have hn2 : Nabla20SRealizesAt 1 (leviCivitaConnectionOfMetric g) (duSec f hf) hS y
      (covStep g 2 hS y) := by
    refine ⟨fun z X slots => ?_, fun X slots => ?_⟩
    · exact totalNabla0SFun_apply_section 1 (metricCov g) X (duSec f hf) z slots
    · exact totalNabla0SFun_apply_section 2 (metricCov g) X hS y slots
  have hR := tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) (duSec f hf) hS
    (duSec f hf y) (hS y) (covStep g 2 hS y)
    (rm13Section_realizes (metricCov g) (metricCov_smooth g)) rfl rfl hn2
    u₁ u₂ (fun _ => u₃)
  have hin : ∀ a b : TangentSpace 𝓘(ℝ, E) y,
      metricTraceInput a b (fun _ : Fin 1 => u₃) = vec3 a b u₃ := by
    intro a b
    funext q
    fin_cases q <;> rfl
  rw [hin, hin] at hR
  rw [hR, curvatureAction0SAt, Fin.sum_univ_one, oneFormAtSlot0S_fin1_eq]
  exact congrArg Neg.neg (metricRm13_duSec g f hf y u₁ u₂ u₃)

end RicciFlow.Geometry.HessianEvolution
