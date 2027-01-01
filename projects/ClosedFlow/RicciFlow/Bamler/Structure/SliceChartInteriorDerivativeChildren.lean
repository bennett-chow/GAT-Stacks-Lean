/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompact
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # Interior derivative estimates for the heat equation: the open orders

The slice-chart interior derivative bounds rest on the interior case of the standard
parabolic estimate, Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, Lemma 9.15(b) (`Lem_std_par_est`), with `τ = r²`, for manifolds
modelled on an arbitrary finite-dimensional inner product space `E` (the model of the
actual closed rows), not only on `ℝⁿ`.

`StdParabolicInteriorModelAt m` is that estimate at spatial order `m` and time order `0`:
if `|Rm| ≤ r⁻²` on `P(x; r, -r²)`, the closure of `B_{g_t}(x, r)` is compact, and `u`
solves the heat equation with `|u| ≤ A` on `P(x; r, -r²)`, the times `(t - r², t]` being
interior regular times, then `|∇^m u| ≤ C(n) A r⁻ᵐ` on `P(x; r/2, -r²/4)`. No volume
hypothesis is used (the volume constant `α` of `HypB` is arbitrary).

* `stdParabolicInteriorModelAt_one`: the order-one case is proved, from
  `Bamler.StdParabolic.conclB_order_one`.
* Orders `2` and `3` are open children. Their standard proof: Shi's local estimate
  (DifferentialGeometry's `shi_curvDerivNorm_on_terminal_ball` and its higher-order
  versions) bounds `|∇Rm| ≤ C r⁻³` and `|∇²Rm| ≤ C r⁻⁴` on a slightly smaller cylinder;
  then a cutoff maximum principle for `|∇^m u|² + K |∇^{m-1} u|²`, as in the
  order-one Bernstein argument.

The bridges `funDerivNorm_two_eq_sqrt_normSq_hessTensorAt` and
`funDerivNorm_one_eq_sqrt_inner_gradient` translate the iterated covariant derivative
norms into the Hessian tensor `hessTensorAt` and the gradient pairing.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal

universe u uE

namespace Bamler.StdParabolic

/-- **Interior Lemma 9.15(b) at order `(m, 0)` on manifolds modelled on an inner product
space.** The constant depends only on the dimension `n` and the order. -/
def StdParabolicInteriorModelAt (m : ℕ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = n →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
    IsSolutionOn S → ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ) (x : M) (t r A α : ℝ),
      HypB S Du u x t r (r ^ 2) A α → Ioc (t - r ^ 2) t ⊆ D.regular →
        Ioc (t - r ^ 2) t ⊆ Du.regular → ConclB S u x t r (r ^ 2) A C m 0

/-- The order-one case holds, with `C = gradConstBCompact n`. -/
theorem stdParabolicInteriorModelAt_one : StdParabolicInteriorModelAt.{u, uE} 1 := by
  intro n
  refine ⟨gradConstBCompact n, (gradConstBCompact_pos n).le, ?_⟩
  intro E _ _ _ hn M _ _ _ _ _ D S hS Du u x t r A α h hreg hregu
  have h1 := conclB_order_one hS h hreg hregu
  rwa [hn] at h1

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- `|∇ f| = g(∇f, ∇f)^{1/2}` for a smooth function. -/
theorem funDerivNorm_one_eq_sqrt_inner_gradient (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    funDerivNorm g 1 f y = Real.sqrt (g.inner y (gradientFun g f y) (gradientFun g f y)) :=
  funDerivNorm_one g hf y

/-- `|∇² f| = |Hess f|` for a smooth function, with the covariant Hessian tensor
`hessTensorAt` and the tensor fiber norm. -/
theorem funDerivNorm_two_eq_sqrt_normSq_hessTensorAt (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    funDerivNorm g 2 f y = Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  simp only [funDerivNorm, hf, dite_true]
  rw [Perelman.CanonicalNeighborhood.iterCov_zeroTensor_two_eq_hessianSec g _ f hf
    (fun z => Tensor0SField.fromScalarField_apply _ f hf z Fin.elim0)]
  have h := hessianSec_eq_hessTensorAt g hf y
  change Real.sqrt (normSq0S g y 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf y)) = _
  rw [h]

end Bridges

end Bamler.StdParabolic
