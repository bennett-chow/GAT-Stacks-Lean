/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorBridge
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm

/-!
# Derivatives of the Hessian used by the commutator formula

With `h = ∇²f`:

* `covStep_hessianSec_symm`: `∇_u h_{vw} = ∇_u h_{wv}` at every point.
* `covStep_covStep_hessianSec_symm`: `∇_a∇_b h_{cd} = ∇_a∇_b h_{dc}`.
* `covStep_covStep_hessianSec_ricci`: the differentiated Ricci identity for `df`,
  `∇_a∇_b h_{cd} - ∇_a∇_c h_{bd} = -∇_a Rm(b, c, d, ∇f) - Rm(b, c, d, ∇_a ∇f)`.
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

/-- The gradient of a smooth function as a smooth vector field. -/
def gradientSection (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞) (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  ⟨fun y => gradientFun g f y, fun y => gradientFun_contMDiffAt g (hf y)⟩

/-- The Hessian is symmetric. -/
theorem hessianSec_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (y : M) (v w : TangentSpace 𝓘(ℝ, E) y) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf y (vec2 v w) =
      hessianSec (metricCov g) (metricCov_smooth g) f hf y (vec2 w v) := by
  rw [DifferentialGeometry.Geometry.hessianSec_metricCov_eq_hessFun,
    DifferentialGeometry.Geometry.hessianSec_metricCov_eq_hessFun]
  exact hessFun_symm_of_boundaryless g hf y v w

/-- A cov-zero extension of a tangent vector. -/
theorem exists_cov_zero_section (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : M)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    ∃ V : ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞) (TangentSpace 𝓘(ℝ, E) : M → Type _),
      V y = v ∧ ∀ W : ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞)
        (TangentSpace 𝓘(ℝ, E) : M → Type _), (metricCov g (fun p => V p) y) (W y) = 0 :=
  TensorLieDeriv.exists_cov_zero_at_apply (metricCov g) y v

/-- `∇h` is symmetric in its last two slots. -/
theorem covStep_hessianSec_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (y : M) (u v w : TangentSpace 𝓘(ℝ, E) y) :
    covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) y (vec3 u v w) =
      covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) y (vec3 u w v) := by
  set hS := hessianSec (metricCov g) (metricCov_smooth g) f hf
  obtain ⟨U, hU⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) y u
  obtain ⟨V, hVy, hV0⟩ := exists_cov_zero_section g y v
  obtain ⟨W, hWy, hW0⟩ := exists_cov_zero_section g y w
  subst hU hVy hWy
  have h1 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) hS y U ![V, W]
    (by intro q; fin_cases q <;> simp [hV0, hW0])
  have h2 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) hS y U ![W, V]
    (by intro q; fin_cases q <;> simp [hV0, hW0])
  have hfun : (fun p : M => hS p (fun q => (![V, W] q) p)) =
      fun p : M => hS p (fun q => (![W, V] q) p) := by
    funext p
    have hv1 : (fun q => (![V, W] q) p) = vec2 (V p) (W p) := by
      funext q; fin_cases q <;> rfl
    have hv2 : (fun q => (![W, V] q) p) = vec2 (W p) (V p) := by
      funext q; fin_cases q <;> rfl
    rw [hv1, hv2, hessianSec_symm]
  have hc1 : (Fin.cons (U y) (fun q => (![V, W] q) y) : Fin 3 → _) =
      vec3 (U y) (V y) (W y) := by
    funext q; fin_cases q <;> rfl
  have hc2 : (Fin.cons (U y) (fun q => (![W, V] q) y) : Fin 3 → _) =
      vec3 (U y) (W y) (V y) := by
    funext q; fin_cases q <;> rfl
  rw [covStep_apply_eq, ← hc1, ← hc2, h1, h2, hfun]

/-- `∇∇h` is symmetric in its last two slots. -/
theorem covStep_covStep_hessianSec_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) (a b c d : TangentSpace 𝓘(ℝ, E) x) :
    covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a b c d) =
      covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a b d c) := by
  set T3 := covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) x a
  obtain ⟨B, hBx, hB0⟩ := exists_cov_zero_section g x b
  obtain ⟨C, hCx, hC0⟩ := exists_cov_zero_section g x c
  obtain ⟨D, hDx, hD0⟩ := exists_cov_zero_section g x d
  subst hA hBx hCx hDx
  have h1 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) T3 x A ![B, C, D]
    (by intro q; fin_cases q <;> simp [hB0, hC0, hD0])
  have h2 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) T3 x A ![B, D, C]
    (by intro q; fin_cases q <;> simp [hB0, hC0, hD0])
  have hfun : (fun p : M => T3 p (fun q => (![B, C, D] q) p)) =
      fun p : M => T3 p (fun q => (![B, D, C] q) p) := by
    funext p
    have hv1 : (fun q => (![B, C, D] q) p) = vec3 (B p) (C p) (D p) := by
      funext q; fin_cases q <;> rfl
    have hv2 : (fun q => (![B, D, C] q) p) = vec3 (B p) (D p) (C p) := by
      funext q; fin_cases q <;> rfl
    rw [hv1, hv2]
    exact covStep_hessianSec_symm g hf p (B p) (C p) (D p)
  have hc1 : (Fin.cons (A x) (fun q => (![B, C, D] q) x) : Fin 4 → _) =
      vec4 (A x) (B x) (C x) (D x) := by
    funext q; fin_cases q <;> rfl
  have hc2 : (Fin.cons (A x) (fun q => (![B, D, C] q) x) : Fin 4 → _) =
      vec4 (A x) (B x) (D x) (C x) := by
    funext q; fin_cases q <;> rfl
  rw [covStep_apply_eq, ← hc1, ← hc2, h1, h2, hfun]

/-- **Differentiated Ricci identity for `df`**:
`∇_a∇_b h_{cd} - ∇_a∇_c h_{bd} = -(∇_a Rm)(b, c, d, ∇f) - Rm(b, c, d, ∇_a ∇f)`. -/
theorem covStep_covStep_hessianSec_ricci (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) (a b c d : TangentSpace 𝓘(ℝ, E) x) :
    covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a b c d) -
      covStep g 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)) x
        (vec4 a c b d) =
      -totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 a b c d (gradientFun g f x)) -
        metricRm04 g x (vec4 b c d ((metricCov g (fun y => gradientFun g f y) x) a)) := by
  set T3 := covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, E)) (F := E)
    (V := TangentSpace 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) x a
  obtain ⟨B, hBx, hB0⟩ := exists_cov_zero_section g x b
  obtain ⟨C, hCx, hC0⟩ := exists_cov_zero_section g x c
  obtain ⟨D, hDx, hD0⟩ := exists_cov_zero_section g x d
  subst hA hBx hCx hDx
  set Zs := gradientSection g hf
  have h1 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) T3 x A ![B, C, D]
    (by intro q; fin_cases q <;> simp [hB0, hC0, hD0])
  have h2 := totalNabla0SFun_eq_mvfderiv_of_cov_zero (metricCov g) T3 x A ![C, B, D]
    (by intro q; fin_cases q <;> simp [hB0, hC0, hD0])
  have hfun : (fun p : M => T3 p (fun q => (![B, C, D] q) p) -
        T3 p (fun q => (![C, B, D] q) p)) =
      fun p : M => -metricRm04 g p (fun q => (![B, C, D, Zs] q) p) := by
    funext p
    have hv1 : (fun q => (![B, C, D] q) p) = vec3 (B p) (C p) (D p) := by
      funext q; fin_cases q <;> rfl
    have hv2 : (fun q => (![C, B, D] q) p) = vec3 (C p) (B p) (D p) := by
      funext q; fin_cases q <;> rfl
    have hv3 : (fun q => (![B, C, D, Zs] q) p) = vec4 (B p) (C p) (D p) (gradientFun g f p) := by
      funext q; fin_cases q <;> rfl
    rw [hv1, hv2, hv3]
    exact covStep_hessianSec_ricci g f hf p (B p) (C p) (D p)
  have hc1 : (Fin.cons (A x) (fun q => (![B, C, D] q) x) : Fin 4 → _) =
      vec4 (A x) (B x) (C x) (D x) := by
    funext q; fin_cases q <;> rfl
  have hc2 : (Fin.cons (A x) (fun q => (![C, B, D] q) x) : Fin 4 → _) =
      vec4 (A x) (C x) (B x) (D x) := by
    funext q; fin_cases q <;> rfl
  have hR := totalNabla0SFun_apply_section 4 (metricCov g) A (metricRm04 g) x
    (fun q => (![B, C, D, Zs] q) x)
  rw [nabla0SFun_eval_smooth_slots] at hR
  have e0 : (metricCov g (fun p => (![B, C, D, Zs] 0) p) x) (A x) = 0 := hB0 A
  have e1 : (metricCov g (fun p => (![B, C, D, Zs] 1) p) x) (A x) = 0 := hC0 A
  have e2 : (metricCov g (fun p => (![B, C, D, Zs] 2) p) x) (A x) = 0 := hD0 A
  have hz : ∀ q : Fin 4,
      metricRm04 g x (Function.update (fun r => (![B, C, D, Zs] r) x) q 0) = 0 :=
    fun q => (metricRm04 g x).map_update_zero _ q
  rw [Fin.sum_univ_four, e0, e1, e2, hz, hz, hz] at hR
  have hc5 : (Fin.cons (A x) (fun q => (![B, C, D, Zs] q) x) : Fin 5 → _) =
      vec5 (A x) (B x) (C x) (D x) (gradientFun g f x) := by
    funext q; fin_cases q <;> rfl
  have hu : Function.update (fun r => (![B, C, D, Zs] r) x) 3
      ((metricCov g (fun p => (![B, C, D, Zs] 3) p) x) (A x)) =
      vec4 (B x) (C x) (D x) ((metricCov g (fun y => gradientFun g f y) x) (A x)) := by
    funext q; fin_cases q <;> rfl
  rw [hc5, hu] at hR
  rw [covStep_apply_eq, ← hc1, ← hc2, h1, h2,
    ← mvfderiv_sub_at _ (mdifferentiableAt_tensor0SField_eval T3 _ x)
      (mdifferentiableAt_tensor0SField_eval T3 _ x),
    hfun, mvfderiv_neg_at _ (mdifferentiableAt_tensor0SField_eval (metricRm04 g) _ x), hR]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Expansion of one slot of a tensor in an orthonormal basis. -/
theorem tensor_update_eq_sum_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) {k : ℕ}
    (T : Tensor0SSpace k 𝓘(ℝ, E) x) (m : Fin k → TangentSpace 𝓘(ℝ, E) x) (i : Fin k)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    T (Function.update m i v) = ∑ l, g.inner x v (b l) * T (Function.update m i (b l)) := by
  have hv := eq_sum_inner_smul_basis g b hON v
  calc T (Function.update m i v) = (T.toContinuousLinearMap m i) v := rfl
    _ = (T.toContinuousLinearMap m i) (∑ l, g.inner x v (b l) • b l) := congrArg _ hv
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl

end RicciFlow.Geometry.HessianEvolution
