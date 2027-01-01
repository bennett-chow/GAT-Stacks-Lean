/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.OrthonormalComponents
import RicciFlow.Bamler.MetricFlow.HeatHessianCutoff

/-!
# The evolution of `|∇²u|²` under Ricci flow, reduced to an exact identity

Let `(g_t)` be a Ricci flow and `u` a solution of the heat equation, `h = ∇²u`. Then
`(∂_t - Δ_L) h = 0`, and the time derivative of the two inverse metrics in `|h|²` contributes
`+4 tr(Ric h²)`, which cancels the Ricci terms of the Lichnerowicz Laplacian. Hence

`□ |∇²u|² = -2 |∇³u|² + 4 Σ R_{kijl} h_{kl} h_{ij}`

in an orthonormal frame, with `R_{kijl} = Rm(e_k, e_i, e_j, e_l)` and
`Rm(X, Y, Z, W) = g(R(X, Y) Z, W)`. On the round sphere of radius `r` this reaction term is
`4 ((tr h)² - |h|²) / r²`. By Cauchy-Schwarz it is at most `4 |Rm| |h|²`, in every dimension.

* `hessRmPairing g f x`: `Σ R_{kijl} h_{kl} h_{ij}` for `h = ∇²f`, in a chosen orthonormal basis.
* `abs_hessRmPairing_le`: `|Σ R_{kijl} h_{kl} h_{ij}| ≤ |Rm| |∇²f|²`.
* `HessianEvolutionIdentityOn`: the exact evolution identity (a statement, not proved here).
* `hessianEvolutionOn_of_identity`: the identity implies `HessianEvolutionOn`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

/-- The regrouping `(k, i, j, l) ↦ ((k, l), (i, j))` of four indices into two pairs. -/
def fourIndexPairEquiv (Idx : Type*) : (Fin 4 → Idx) ≃ (Fin 2 → Idx) × (Fin 2 → Idx) where
  toFun m := (![m 0, m 3], ![m 1, m 2])
  invFun pq := ![pq.1 0, pq.2 0, pq.2 1, pq.1 1]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv pq := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open scoped Classical in
/-- The curvature reaction term `Σ R_{kijl} h_{kl} h_{ij}` of `□ |∇²f|²`, `h = ∇²f`, computed in a
chosen `g`-orthonormal basis `(e_a)` of `T_x M`, with `R_{kijl} = Rm(e_k, e_i, e_j, e_l)`; `0` if
`f` is not smooth. -/
def hessRmPairing (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    ∑ m : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x)),
      curvCovDeriv g 0 x (fun p => Classical.choose (exists_orthonormal_basis g x) (m p)) *
        (hessianSec (metricCov g) (metricCov_smooth g) f hf x
            (fun j => Classical.choose (exists_orthonormal_basis g x) (![m 0, m 3] j)) *
          hessianSec (metricCov g) (metricCov_smooth g) f hf x
            (fun j => Classical.choose (exists_orthonormal_basis g x) (![m 1, m 2] j)))
  else 0

omit [SigmaCompactSpace M] in
/-- **Cauchy-Schwarz for the reaction term:** `|Σ R_{kijl} h_{kl} h_{ij}| ≤ |Rm| |∇²f|²`, with the
full tensor norms. -/
theorem abs_hessRmPairing_le (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    |hessRmPairing g f x| ≤ curvDerivNorm 0 g x * hessNormSq g f x := by
  by_cases hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  swap
  · simp only [hessRmPairing, hf, dite_false, abs_zero, hessNormSq]
    simp
  set b := Classical.choose (exists_orthonormal_basis g x) with hb
  have horth := Classical.choose_spec (exists_orthonormal_basis g x)
  rw [← hb] at horth
  set Hx := hessianSec (metricCov g) (metricCov_smooth g) f hf x with hHx
  set R : (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x))) → ℝ :=
    fun m => curvCovDeriv g 0 x (fun p => b (m p)) with hR
  set P : (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) → ℝ :=
    fun p => Hx (fun j => b (p j)) with hP
  have hpair : hessRmPairing g f x =
      ∑ m, R m * (P (fourIndexPairEquiv _ m).1 * P (fourIndexPairEquiv _ m).2) := by
    simp only [hessRmPairing, hf, dite_true]
    rfl
  have hRsq : ∑ m, R m ^ 2 = curvDerivNormSq 0 g x :=
    compNormSqMulti_orthoBasis_eq_normSq0S (s := 4) g b horth (curvCovDeriv g 0 x)
  have hPsq : ∑ p, P p ^ 2 = hessNormSq g f x := by
    rw [hessNormSq_eq g hf x]
    exact compNormSqMulti_orthoBasis_eq_normSq0S (s := 2) g b horth Hx
  have hTsq : ∑ m, (P (fourIndexPairEquiv _ m).1 * P (fourIndexPairEquiv _ m).2) ^ 2 =
      hessNormSq g f x ^ 2 := by
    rw [Equiv.sum_comp (fourIndexPairEquiv _) (fun pq => (P pq.1 * P pq.2) ^ 2),
      Fintype.sum_prod_type]
    simp only [mul_pow]
    rw [← Finset.sum_mul_sum, hPsq, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R
    (fun m => P (fourIndexPairEquiv _ m).1 * P (fourIndexPairEquiv _ m).2)
  rw [hRsq, hTsq] at hcs
  rw [hpair]
  refine (Real.abs_le_sqrt hcs).trans_eq ?_
  have hR0 : 0 ≤ curvDerivNormSq 0 g x := normSq0S_nonneg g x (0 + 4) (curvCovDeriv g 0 x)
  rw [Real.sqrt_mul hR0, Real.sqrt_sq (hessNormSq_nonneg g f x)]
  rfl

end Pairing

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **The evolution identity of `|∇²u|²`** on a manifold `M` modelled by `I`: for every Ricci
flow, every solution `u` of the heat equation, every time `t` regular for both and every `x`,
`∂_t |∇²u|²(x) = Δ|∇²u|²(x) - 2 |∇³u|²(x) + 4 Σ R_{kijl} h_{kl} h_{ij}`, `h = ∇²u_t(x)`. -/
def HessianEvolutionIdentityOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ∀ t : ℝ, t ∈ D.regular → t ∈ Du.regular → ∀ x : M,
        HasDerivAt (fun s => hessNormSq (S.base.metric s) (u s) x)
          (laplacianAt (flowG S) t (hessNormSq (S.base.metric t) (u t)) x -
              2 * hess3NormSq (S.base.metric t) (u t) x +
            4 * hessRmPairing (S.base.metric t) (u t) x) t

/-- The exact evolution identity implies the evolution inequality
`□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²`. -/
theorem hessianEvolutionOn_of_identity {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hId : HessianEvolutionIdentityOn I M) : HessianEvolutionOn I M := by
  intro D S hS Du u hu T t hT ht htD htu x
  have hd := hId D S hS Du u hu t htD htu x
  rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
    heatOperator_eq_laplacianAt, hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)]
  have h1 := abs_hessRmPairing_le (S.base.metric t) (u t) x
  have h2 := le_abs_self (hessRmPairing (S.base.metric t) (u t) x)
  linarith

end Identity

end Bamler.StdParabolic
