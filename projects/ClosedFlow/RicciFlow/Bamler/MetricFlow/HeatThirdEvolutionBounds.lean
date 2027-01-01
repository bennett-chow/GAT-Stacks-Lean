/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdEvolutionOrderTwo

/-!
# Norm bounds for the terms of `(∂_t - Δ) ∇³u`

For a covariant 2-tensor field `B` (later `B = ∇²u`), with `n = dim M`, `|·|` the tensor norm,
`RS = ricciSwapField g 2 B`:

* `sqrt_normSq_trace_le`: `|tr₀₁ C| ≤ n^((s+2)/2) |C|`.
* `sqrt_normSq_covStep_hessReaction_le`: `|∇Q(B)| ≤ 2 n^(5/2) |∇RS|`.
* `sqrt_normSq_lapCommField_two_le`: `|Δ∇B - ∇ΔB| ≤ n^(5/2) (|∇RS| + |ricciSwapField ∇B|)`.
* `abs_nablaRicci_basis_le`: `|∇Ric(e_a, e_b, e_c)| ≤ n |∇Rm|`.
* `sqrt_normSq_gammaTerm_le`: the bound for `Σ_i B(…, Γ̇(v_i, w), …)` from a bound on the
  components of `Γ̇`.
-/

set_option autoImplicit false

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.HessianEvolution RicciFlow.Geometry.ThirdCommutator
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

omit [T2Space M] in
/-- `|tr₀₁ C| ≤ n^((s+2)/2) |C|`. -/
theorem sqrt_normSq_trace_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {s : ℕ} (C : TF (s + 2))
    (x : M) :
    Real.sqrt (normSq0S g x s (metricTraceFirstTwoField g C x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
        Real.sqrt (normSq0S g x (s + 2) (C x)) := by
  rw [metricTraceFirstTwoField_apply]
  have h := Real.sqrt_le_sqrt (trace_normSq_rank_le g (C x))
  rwa [Real.sqrt_mul (by positivity)] at h

/-- `|∇ tr₀₁ (σ A)| ≤ n^(5/2) |∇A|` for a 4-tensor `A` and a slot permutation `σ`. -/
theorem sqrt_normSq_covStep_trace_perm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (A : TF 4)
    (σ : Fin (2 + 2) ≃ Fin (2 + 2)) (x : M) :
    Real.sqrt (normSq0S g x 3 (covStep g 2 (metricTraceFirstTwoField g
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) σ A)) x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * Real.sqrt (normSq0S g x 5 (covStep g 4 A x)) := by
  rw [covStep_metricTrace]
  refine (sqrt_normSq_trace_le g _ x).trans_eq ?_
  rw [Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr', covStep_domDomCongr_frontExtend,
    Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr']

/-- `|∇Q(B)| ≤ 2 n^(5/2) |∇ ricciSwapField B|`. -/
theorem sqrt_normSq_covStep_hessReaction_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2)
    (x : M) :
    Real.sqrt (normSq0S g x 3 (covStep g 2 (hessReactionField g B) x)) ≤
      2 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
        Real.sqrt (normSq0S g x 5 (covStep g 4 (ricciSwapField g 2 B) x)) := by
  rw [hessReactionField, covStep_smul, covStep_add, ContMDiffSection.coe_smul, Pi.smul_apply,
    Tensor0SBundle.normSq0S_smul, ContMDiffSection.coe_add, Pi.add_apply, neg_one_sq, one_mul]
  refine (sqrt_normSq0S_add_le g x _ _ _).trans ?_
  have h1 := sqrt_normSq_covStep_trace_perm_le g (ricciSwapField g 2 B) qSwapPerm1 x
  have h2 := sqrt_normSq_covStep_trace_perm_le g (ricciSwapField g 2 B) qSwapPerm2 x
  linarith

/-- `|Δ∇B - ∇ΔB| ≤ n^(5/2) (|∇ ricciSwapField B| + |ricciSwapField ∇B|)`. -/
theorem sqrt_normSq_lapCommField_two_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2)
    (x : M) :
    Real.sqrt (normSq0S g x 3 (lapCommField g 2 B x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
        (Real.sqrt (normSq0S g x 5 (covStep g 4 (ricciSwapField g 2 B) x)) +
          Real.sqrt (normSq0S g x 5 (ricciSwapField g 3 (covStep g 2 B) x))) := by
  rw [lapCommField, ContMDiffSection.coe_add, Pi.add_apply]
  refine (sqrt_normSq0S_add_le g x _ _ _).trans ?_
  have h1 := sqrt_normSq_trace_le g (covStep g (2 + 2) (ricciSwapField g 2 B)) x
  have h2 := sqrt_normSq_trace_le g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
    (frontExtendEquiv (swap01 2)) (ricciSwapField g (2 + 1) (covStep g 2 B))) x
  rw [Tensor0SField.domDomCongr_apply, normSq0S_domDomCongr'] at h2
  rw [mul_add]
  exact add_le_add h1 h2

/-- `|∇Ric(e_a, e_b, e_c)| ≤ n |∇Rm|` in an orthonormal basis. -/
theorem abs_nablaRicci_basis_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) (A B C : Fin n) :
    |totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b A) (vec2 (b B) (b C)))| ≤
      (n : ℝ) * curvDerivNorm 1 g x := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  have hall := levi_civita_bianchi_trace_identities g b identityInvMetric hinv
  dsimp only at hall
  obtain ⟨-, -, hNRic⟩ := hall
  have h := hNRic (b A) (b B) (b C)
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  have hc : (Fin.cons (b A) (vec2 (b B) (b C)) : Fin 3 → _) = vec3 (b A) (b B) (b C) := by
    funext q
    fin_cases q <;> rfl
  have hDR : totalNabla0SFun 2 (metricCov g) (metricRicci g) x
      (Fin.cons (b A) (vec2 (b B) (b C))) =
      ∑ k, totalNabla0SFun 4 (metricCov g) (metricRm04 g) x
        (vec5 (b A) (b k) (b B) (b C) (b k)) := by
    rw [hc]
    exact h
  rw [hDR]
  have hterm : ∀ k : Fin n, |totalNabla0SFun 4 (metricCov g) (metricRm04 g) x
      (vec5 (b A) (b k) (b B) (b C) (b k))| ≤ curvDerivNorm 1 g x := by
    intro k
    have h5 : vec5 (b A) (b k) (b B) (b C) (b k) = fun a => b (![A, k, B, C, k] a) := by
      funext a
      fin_cases a <;> rfl
    rw [curvDerivNorm_one_eq, h5]
    have := abs_apply_basis_le g x b hON (covStep g 4 (metricRm04 g) x) ![A, k, B, C, k]
    rwa [covStep_apply] at this
  calc |∑ k, totalNabla0SFun 4 (metricCov g) (metricRm04 g) x
        (vec5 (b A) (b k) (b B) (b C) (b k))|
      ≤ ∑ _k : Fin n, curvDerivNorm 1 g x :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
    _ = (n : ℝ) * curvDerivNorm 1 g x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [T2Space M] in
/-- **The bound for the connection-variation term** `Σ_i B(…, L(v_i, w), …)`, given a bound
`c` on the components of `L` in an orthonormal basis. -/
theorem sqrt_normSq_gammaTerm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) ℝ
      (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (G : Tensor0SSpace 3 𝓘(ℝ, E) x)
    (hG : ∀ v : Fin 3 → TangentSpace 𝓘(ℝ, E) x,
      G v = ∑ i : Fin 2, B x (Function.update (Fin.tail v) i (L (Fin.tail v i) (v 0))))
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ p w l, |g.inner x (L (b p) (b w)) (b l)| ≤ c) :
    Real.sqrt (normSq0S g x 3 G) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) *
        (2 * (Module.finrank ℝ E : ℝ) * (c * Real.sqrt (normSq0S g x 2 (B x)))) := by
  classical
  rw [show Module.finrank ℝ E = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) from rfl]
  set a := Real.sqrt (normSq0S g x 2 (B x))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  refine sqrt_normSq0S_le_of_component_le g x b hON G (by positivity) fun idx => ?_
  rw [hG]
  have hterm : ∀ i : Fin 2, |B x (Function.update (Fin.tail (fun a => b (idx a))) i
      (L (Fin.tail (fun a => b (idx a)) i) (b (idx 0))))| ≤
      (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) : ℝ) * (c * a) := by
    intro i
    rw [tensor_update_eq_sum_basis g b hON]
    have htail : Fin.tail (fun a => b (idx a)) = fun q => b (idx q.succ) := rfl
    rw [htail]
    calc |∑ l, g.inner x (L (b (idx i.succ)) (b (idx 0))) (b l) *
          B x (Function.update (fun q => b (idx q.succ)) i (b l))|
        ≤ ∑ _l : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)), c * a := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, fun_basis_update]
          exact mul_le_mul (hL _ _ _) (abs_apply_basis_le g x b hON _ _) (abs_nonneg _) hc
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc |∑ i : Fin 2, B x (Function.update (Fin.tail (fun a => b (idx a))) i
        (L (Fin.tail (fun a => b (idx a)) i) (b (idx 0))))|
      ≤ ∑ _i : Fin 2, (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) : ℝ) * (c * a) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Bamler.StdParabolic
