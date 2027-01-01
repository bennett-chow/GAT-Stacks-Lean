/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.Forcing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay

/-! # Intrinsic estimates for the rotation forcing

Pointwise quantitative form of Law's equation (3.10) in the earlier full version
(arXiv:2505.20576v3), as used in Proposition 3.1 of version 4.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E₄) (H := E₄) (I := I₄) (M := M) ∞

/-- The actual pointwise norm of the forcing is bounded by six times the norm of
the first covariant derivative of the strain, plus the bracket norm. -/
theorem weightedVectorLaplacian_norm_le_strain_bracket (hs : gradientRicciSoliton g p 0)
    (U : Vec) (h : Field 2) (hh : ∀ x v w, h x (vec2 (I := I₄) v w) = lieDerivMetric g U x v w)
    (x : M) :
    let Z := weightedVectorLaplacian g p U x
    let T := VectorField.mlieBracket I₄ U (gradG g p) x
    √(g.inner x Z Z) ≤ 6 * √(normSq0S g x 3 (metricNabla0S g h x)) + √(g.inner x T T) := by
  classical
  dsimp only
  let Z := weightedVectorLaplacian g p U x
  let T := VectorField.mlieBracket I₄ U (gradG g p) x
  let D := metricNabla0S g h x
  let s := √(g.inner x Z Z)
  let t := √(g.inner x T T)
  let b := √(normSq0S g x 3 D)
  change s ≤ 6 * b + t
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs₀ with h0 | hpos
  · rw [← h0]
    positivity
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hd : Module.finrank ℝ (TangentSpace I₄ x) = 4 := finrank_euclideanSpace_fin
  let a := e.reindex (finCongr hd)
  have ha (i j : Fin 4) : g.inner x (a i) (a j) = if i = j then 1 else 0 := by simp [a, he]
  let F (v w z : TangentSpace I₄ x) := D (Fin.cons v (vec2 (I := I₄) w z))
  have h₁ (i : Fin 4) : |F (a i) (a i) Z| ≤ b * s := by
    simpa [F, vec2, Fin.prod_univ_succ, ha, s, b] using
      abs_apply_le_sqrt_normSq0S g x 3 a ha D (Fin.cons (a i) (vec2 (I := I₄) (a i) Z))
  have h₂ (i : Fin 4) : |F Z (a i) (a i)| ≤ b * s := by
    simpa [F, vec2, Fin.prod_univ_succ, ha, s, b] using
      abs_apply_le_sqrt_normSq0S g x 3 a ha D (Fin.cons Z (vec2 (I := I₄) (a i) (a i)))
  let P (i : Fin 4) := F (a i) (a i) Z - 1/2 * F Z (a i) (a i)
  have hP (i : Fin 4) : P i ≤ 3/2 * (b * s) := by
    have hu := (abs_le.mp (h₁ i)).2
    have hl := (abs_le.mp (h₂ i)).1
    dsimp [P]
    linarith
  have hZ := weightedVectorLaplacian_eq_div_strain_bracket hs U h hh x a ha Z
  change g.inner x Z Z = (∑ i, P i) + g.inner x T Z at hZ
  have hS : (∑ i, P i) ≤ 6 * (b * s) := by
    calc
      _ ≤ ∑ _i : Fin 4, 3/2 * (b * s) := Finset.sum_le_sum fun i _ => hP i
      _ = _ := by simp; ring
  have hT := (le_abs_self _).trans (Riemannian.abs_inner_le_sqrt_mul_sqrt g x T Z)
  change g.inner x T Z ≤ t * s at hT
  have hSq : s ^ 2 = g.inner x Z Z := Real.sq_sqrt (metric_inner_self_nonneg g x Z)
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [hZ, hT, hS, hSq]

end BryantBlueprint
