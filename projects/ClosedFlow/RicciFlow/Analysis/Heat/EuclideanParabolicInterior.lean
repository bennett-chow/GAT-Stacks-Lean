/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof
import RicciFlow.Analysis.Heat.ParabolicInteriorChartChildren
import RicciFlow.Analysis.Parabolic.LocalCylinder.EventualJetBounds
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetBounds
import RicciFlow.Analysis.Calculus.MixedJetSumBound
import RicciFlow.Analysis.Calculus.MixedJetEvaluation
import RicciFlow.Analysis.Calculus.UniformCompositionJets

/-! # The Euclidean parabolic interior estimate over Moser's local maximum principle

We prove `EuclideanParabolicInteriorStatement d` (from
`RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundProof`) over one named child,
`EuclideanMoserBoundStatement d` (Moser's local maximum principle): on a fixed cylinder, a
solution of `∂_t u = A^{ab} ∂_a ∂_b u + drift · ∇u + c u` with `A` uniformly elliptic and
`A, drift, c` bounded in `C¹` in space, with a uniform bound on its slice `L^p` norms
(`p ≥ 1`), is bounded on a smaller cylinder by a constant depending only on the data.

The interior higher regularity is not a child: it is the proved theorem
`RicciFlow.Analysis.Parabolic.LocalCylinder.exists_eventual_inner_mixed_jet_bound`
(`L^∞` bound ⇒ every mixed jet on a smaller cylinder).

Proved here:
1. time reversal `σ ↦ -σ` reduces `ε < 0` to `ε > 0`, the window being symmetric
   (`euclideanParabolicInterior_of_pos`);
2. the equation `∂_σ w = ε jetLaplacian + c w` is the `cylinderOperator` equation with
   coefficients `ε G⁻¹` and `-ε G^{ab} Γ^k_ab e_k` (`cylinderOperator_eq_of_hasDerivAt`);
3. the coefficient bookkeeping (`euclideanCoefficientCylinder_of_inverseMetric`): these
   coefficients and `c` are eventually smooth, uniformly elliptic and bounded in every mixed
   jet on closed cylinders inside the window. `G⁻¹ = (det G)⁻¹ adj G` with `det G ≥ λ^d`
   (`euclideanInverseMetricSmooth`), `∂G` is a slice derivative of the scalar function
   (`euclideanMetricDerivSmooth`), `G⁻¹ ≥ λ / ((d + 1) Λ²)` (`euclideanInverseMetricElliptic`),
   and mixed jets are components of full jets (`exists_mixed_jet_bound_of_full`);
4. Moser on small cylinders and compactness give a uniform `L^∞` bound on compacta;
5. the jet theorem, the finite mixed-to-full recursion `exists_full_jet_bound_of_mixed_le`
   (adapted from `RicciFlow.Analysis.Calculus.Compactness.exists_uniform_full_jet_bound_of_mixed`)
   and compactness give the `C^m` bounds (`euclideanParabolicInteriorPos_of_children`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open RicciFlow.Bamler.Structure RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-! ## Coefficients of `ε Δ_G` in `cylinderOperator` form -/

/-- The leading coefficient `ε G⁻¹` of `ε Δ_G`, `G_ab = B(e_a, e_b)`. -/
def epiCoeffMatrix {d : ℕ} (ε : ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ε • (coordJet (B t) (fun _ => 0) x).1⁻¹

/-- The drift `-ε G^{ab} Γ^k_ab e_k` of `ε Δ_G`. -/
def epiCoeffDrift {d : ℕ} (ε : ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k, (-ε * ∑ a, ∑ b, (coordJet (B t) (fun _ => 0) x).1⁻¹ a b *
      jetChristoffel (coordJet (B t) (fun _ => 0) x) k a b) •
    EuclideanSpace.basisFun (Fin d) ℝ k

/-! ## The child and the intermediate statements -/

/-- **Child (Moser's local maximum principle, Euclidean, fixed cylinder).** Fix a cylinder
`[a, b] × B(x₀, R)`, an inner cylinder `[a₁, b] × B̄(x₀, r)` (`a < a₁ < b`, `r < R`), an
ellipticity constant `ell > 0`, a coefficient bound `K`, an exponent `p ≥ 1` and a slice
bound `M`. There is `C` such that every smooth solution `u` of
`∂_t u = A^{ab} ∂_a ∂_b u + drift · ∇u + c u` (`cylinderOperator … = c u`) on the cylinder,
with `A` symmetric and `ell`-elliptic and `A, drift, c` bounded by `K` together with their
first spatial derivatives, and `∫_{B(x₀, R)} |u(t)|^p ≤ M` for every `t ∈ [a, b]`, satisfies
`|u| ≤ C` on the inner cylinder.

Source: J. Moser, *A Harnack inequality for parabolic differential equations*, CPAM 17
(1964); G. Lieberman, *Second order parabolic differential equations*, Theorem 6.17 (local
maximum principle, any `p > 0`); Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. III, Thm. 8.1.
Why true: `A^{ab} ∂_a ∂_b u = ∂_a (A^{ab} ∂_b u) - (∂_a A^{ab}) ∂_b u`, so `u` solves a
divergence-form equation with bounded measurable coefficients and bounded drift; `u⁺` and
`u⁻` are weak subsolutions, and the local maximum principle bounds them by their
space-time `L^p` norm, which is at most `((b - a) M)^{1/p}`. The constant is translation
invariant in `x₀` and independent of `U`. For `d = 0` the ball is a point of measure one. -/
def EuclideanMoserBoundStatement (d : ℕ) : Prop :=
  ∀ (a a₁ b R r ell K p M : ℝ), a < a₁ → a₁ < b → r < R → 0 < ell → 1 ≤ p →
    ∃ C : ℝ, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin d)))
      (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (drift : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (c u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen U → closedBall x₀ R ⊆ U →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U) →
      (∀ i j, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => A q.1 q.2 i j)
        (Icc a b ×ˢ ball x₀ R)) →
      ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ ball x₀ R) →
      ContDiffOn ℝ ∞ (Function.uncurry c) (Icc a b ×ˢ ball x₀ R) →
      (∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian) →
      (∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : Fin d → ℝ,
        ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j) →
      (∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ j ≤ 1,
        (∀ i l, ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K) ∧
        ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K) →
      (∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
        cylinderOperator a b (EuclideanSpace.basisFun (Fin d) ℝ) A drift u t x =
          c t x * u t x) →
      (∀ t ∈ Icc a b, ∫⁻ x in ball x₀ R, ENNReal.ofReal (|u t x| ^ p) ≤ ENNReal.ofReal M) →
      ∀ t ∈ Icc a₁ b, ∀ x ∈ closedBall x₀ r, |u t x| ≤ C

/-- **Coefficient bookkeeping on a closed cylinder** (proved in
`euclideanCoefficientCylinder_of_inverseMetric`). Under the coefficient
hypotheses of `EuclideanParabolicInteriorStatement` and `ε > 0`, on a cylinder
`[a, b] × B̄(x₀, R)` inside the window, the coefficients `ε G⁻¹` (`epiCoeffMatrix`) and
`-ε G^{ab} Γ^k_ab e_k` (`epiCoeffDrift`) and the potential `c` are eventually smooth on
`[a, b] × B(x₀, R)`, `ε G⁻¹` is eventually uniformly elliptic there, and for all `k, m` every
mixed jet `∂_x^j ∂_t^i` (`i ≤ k`, `j ≤ m`, time derivatives within `[a, b]`) of the three is
eventually bounded by one constant.

Why true (pure calculus): the cylinder is compact in the window, so eventually
`G ≥ λ` there; the order-zero bound on `B` gives `G ≤ Λ`, hence `ε G⁻¹ ≥ ε / Λ`. `B i σ z`
is bilinear, so `B i σ = Σ_ab B i σ (·) e_a e_b • (e_a^* ⊗ e_b^*)` and the jets of
`G_ab`, `∂_l G_ab` are jets of `(σ, z, v, v') ↦ B i σ z v v'` at basis vectors. Matrix
inversion is smooth on the compact set `{λ ≤ G ≤ Λ}` of invertible matrices, so Faà di
Bruno and Leibniz bound every jet of `G⁻¹` and of `G^{ab} Γ^k_ab` uniformly. Since
`[a, b] ⊆ (-η, η)` is interior, the within-`[a, b]` time derivatives are restrictions of
the full ones, and each mixed jet is a component of a full jet. -/
def EuclideanCoefficientCylinderStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (c : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (η ε a b R : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)),
    IsOpen U → 0 < ε → a < b → 0 ≤ R → -η < a → b < η → closedBall x₀ R ⊆ U →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ᶠ i in atTop, ∀ σ z v v', B i σ z v v' = B i σ z v' v) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) c →
    ∃ ell : ℝ, 0 < ell ∧
      (∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) => epiCoeffMatrix ε (B n) q.1 q.2 i j)
        (Icc a b ×ˢ ball x₀ R)) ∧
      (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (epiCoeffDrift ε (B n)))
        (Icc a b ×ˢ ball x₀ R)) ∧
      (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (c n) (Icc a b ×ˢ ball x₀ R)) ∧
      (∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : Fin d → ℝ,
        ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, epiCoeffMatrix ε (B n) t x i j * z i * z j) ∧
      ∀ k m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
        ∀ i ≤ k, ∀ j ≤ m,
          (∀ l q, ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
            (fun s => epiCoeffMatrix ε (B n) s y l q) (Icc a b) t) x‖ ≤ K) ∧
          ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
            (fun s => epiCoeffDrift ε (B n) s y) (Icc a b) t) x‖ ≤ K ∧
          ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
            (fun s => c n (s, y)) (Icc a b) t) x‖ ≤ K

/-- **The inverse metric is uniformly smooth** (proved in `euclideanInverseMetricSmooth`).
Under the symmetry, smoothness and ellipticity hypotheses on `B` of
`EuclideanParabolicInteriorStatement`, let `W` be open and `Q` compact with
`W ⊆ Q ⊆ (-η, η) × U`. Then every entry of `G⁻¹`, `G_ab = B(e_a, e_b)`,
is eventually uniformly smooth on `W`.

Why true: eventually `G ≥ λ` on `Q` (so `G` is invertible there), and the entries
`G_ab(σ, z) = B σ z e_a e_b` are eventually uniformly smooth on `W` (composition of the
scalar function with an affine map). The values of `G` on `Q` lie, eventually, in the compact
set `{|G_ab| ≤ Λ, zᵀ G z ≥ λ |z|²}` of invertible matrices, on which matrix inversion has
bounded derivatives of each order; the Faà di Bruno bound
(`norm_iteratedFDerivWithin_comp_le`) then bounds every jet of `G⁻¹` uniformly on compact
subsets of `W`. Source: standard calculus. -/
def EuclideanInverseMetricSmoothStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (η : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (W Q : Set (ℝ × EuclideanSpace ℝ (Fin d))),
    IsOpen U → IsOpen W → IsCompact Q → W ⊆ Q → Q ⊆ Ioo (-η) η ×ˢ U →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ᶠ i in atTop, ∀ σ z v v', B i σ z v v' = B i σ z v' v) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    ∀ a b, EventuallyUniformlySmoothOn W
      (fun n q => (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ a b)

/-- **The first derivatives of the metric are uniformly smooth** (proved in
`euclideanMetricDerivSmooth`). If
`(σ, z, v, v') ↦ B i σ z v v'` is eventually uniformly smooth on
`(-η, η) × U × ℝ^d × ℝ^d` and `W ⊆ (-η, η) × U` is open, then
`(σ, z) ↦ ∂_l G_ab = (D_z B i σ) z e_l e_a e_b` is eventually uniformly smooth on `W`.

Why true: `B i σ z` is bilinear, so `B i σ z = Σ_ab B i σ z e_a e_b • (e_a^* ⊗ e_b^*)`;
hence `z ↦ B i σ z` is smooth on `U` as a bilinear-form valued map, and
`(D_z B i σ) z e_l e_a e_b` is the partial derivative in the direction `(0, e_l, 0, 0)` of the
scalar function at `(σ, z, e_a, e_b)`. Each jet of it is a component of a jet of the scalar
function of one order higher, bounded on the compact set `K × {e_a} × {e_b}` for compact
`K ⊆ W`. -/
def EuclideanMetricDerivSmoothStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (η : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (W : Set (ℝ × EuclideanSpace ℝ (Fin d))),
    IsOpen U → IsOpen W → W ⊆ Ioo (-η) η ×ˢ U →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    ∀ l a b, EventuallyUniformlySmoothOn W
      (fun n q => (coordJet (B n q.1) (fun _ => 0) q.2).2.1 l a b)

/-- **The inverse metric is uniformly elliptic** (proved in
`euclideanInverseMetricElliptic`). Under the smoothness and ellipticity hypotheses on `B` of
`EuclideanParabolicInteriorStatement`, on every compact `Q ⊆ (-η, η) × U` there is
`ell > 0` with `ell |z|² ≤ zᵀ G⁻¹ z` eventually on `Q`.

Why true: eventually `zᵀ G z ≥ λ |z|²` on `Q` (hypothesis), and `|B σ z v v'| ≤ Λ` for
`|v|, |v'| ≤ 1`, `(σ, z) ∈ Q` (order-zero bound of the scalar function on the compact
`Q × B̄(0, 1) × B̄(0, 1)`), so `|G w|² ≤ d Λ² |w|²`. With `w = G⁻¹ z`:
`zᵀ G⁻¹ z = (G w)ᵀ w = wᵀ G w ≥ λ |w|² ≥ λ (d Λ²)⁻¹ |z|²`. -/
def EuclideanInverseMetricEllipticStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (η : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))),
    IsOpen U → IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ q ∈ Q, ∀ z : Fin d → ℝ,
      ell * (∑ i, z i ^ 2) ≤
        ∑ i, ∑ j, (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ i j * z i * z j

/-- The inverse metric statement consumed by `euclideanCoefficientCylinder_of_inverseMetric`
(proved in `euclideanInverseMetric`): on an open
`W` inside a compact `Q ⊆ (-η, η) × U`, the entries of `G⁻¹` and the contractions
`G^{ab} Γ^k_ab` are eventually uniformly smooth, and `G⁻¹` is eventually uniformly elliptic. -/
def EuclideanInverseMetricStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (η : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (W Q : Set (ℝ × EuclideanSpace ℝ (Fin d))),
    IsOpen U → IsOpen W → IsCompact Q → W ⊆ Q → Q ⊆ Ioo (-η) η ×ˢ U →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ᶠ i in atTop, ∀ σ z v v', B i σ z v v' = B i σ z v' v) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    (∀ a b, EventuallyUniformlySmoothOn W
      (fun n q => (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ a b)) ∧
    (∀ k, EventuallyUniformlySmoothOn W (fun n q => ∑ a, ∑ b,
      (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ a b *
        jetChristoffel (coordJet (B n q.1) (fun _ => 0) q.2) k a b)) ∧
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ q ∈ W, ∀ z : Fin d → ℝ,
      ell * (∑ i, z i ^ 2) ≤
        ∑ i, ∑ j, (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ i j * z i * z j

/-- `EuclideanParabolicInteriorStatement d` restricted to `ε > 0`. -/
def EuclideanParabolicInteriorPosStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (c w : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (η ε p : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen U → 0 < η → 0 < ε → 1 ≤ p →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ᶠ i in atTop, ∀ σ z v v', B i σ z v v' = B i σ z v' v) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) c →
    (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (w i) (Ioo (-η) η ×ˢ U)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∀ᶠ i in atTop, ∀ q ∈ Q,
      HasDerivAt (fun τ => w i (τ, q.2))
        (ε * jetLaplacian (coordJet (B i q.1) (fun z => w i (q.1, z)) q.2) + c i q * w i q)
        q.1) →
    (∀ K ⊆ U, IsCompact K → ∀ a : ℝ, 0 < a → a < η → ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ σ ∈ Icc (-a) a, ∫⁻ z in K, ENNReal.ofReal (|w i (σ, z)| ^ p) ≤ ENNReal.ofReal C) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) w

/-! ## Compactness -/

/-- Local eventual bounds near every point of a compact set give one eventual bound on it. -/
theorem eventually_bound_of_local {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) (φ : ℕ → X → ℝ)
    (h : ∀ q ∈ Q, ∃ V ∈ 𝓝 q, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ V, φ n y ≤ C) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ Q, φ n y ≤ C := by
  classical
  choose! V hV C hC using h
  obtain ⟨t, htQ, hcover⟩ := hQ.elim_nhds_subcover V hV
  refine ⟨∑ x ∈ t, max (C x) 0, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ x ∈ t, ∀ y ∈ V x, φ n y ≤ C x :=
    (Filter.eventually_all_finset t).2 fun x hx => hC x (htQ x hx)
  filter_upwards [hall] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  calc φ n y ≤ C x := hn x hx y hyx
    _ ≤ max (C x) 0 := le_max_left _ _
    _ ≤ ∑ x ∈ t, max (C x) 0 :=
      Finset.single_le_sum (f := fun x => max (C x) 0) (fun _ _ => le_max_right _ _) hx

/-! ## The equation in `cylinderOperator` form -/

/-- `ε G⁻¹` is symmetric when `B` is. -/
theorem epiCoeffMatrix_isHermitian {d : ℕ} (ε : ℝ)
    {B : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {t : ℝ}
    (hs : ∀ z v v', B t z v v' = B t z v' v) (x : EuclideanSpace ℝ (Fin d)) :
    (epiCoeffMatrix ε B t x).IsHermitian := by
  have hG : (coordJet (B t) (fun _ => 0) x).1.IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by simp [coordJet, hs]
  exact hG.inv.smul (IsSelfAdjoint.all ε)

/-- The finite-sum identity behind `epsilon_jetLaplacian_eq`. -/
theorem sum_jet_algebra {d : ℕ} (ε : ℝ) (G H : Fin d → Fin d → ℝ) (D : Fin d → ℝ)
    (Γ : Fin d → Fin d → Fin d → ℝ) :
    ε * ∑ a, ∑ b, G a b * (H a b - ∑ k, D k * Γ k a b) =
      (∑ a, ∑ b, ε * G a b * H a b) + ∑ k, (-ε * ∑ a, ∑ b, G a b * Γ k a b) * D k := by
  calc ε * ∑ a, ∑ b, G a b * (H a b - ∑ k, D k * Γ k a b)
      = ∑ a, ∑ b, (ε * G a b * H a b + ∑ k, (-ε * (G a b * Γ k a b)) * D k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hk : ∑ k, (-ε * (G a b * Γ k a b)) * D k =
            -(ε * G a b * ∑ k, D k * Γ k a b) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hk]
        ring
    _ = (∑ a, ∑ b, ε * G a b * H a b) + ∑ k, (-ε * ∑ a, ∑ b, G a b * Γ k a b) * D k := by
        simp only [Finset.sum_add_distrib]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]

/-- `ε jetLaplacian` written with the coefficients `epiCoeffMatrix` and `epiCoeffDrift`. -/
theorem epsilon_jetLaplacian_eq {d : ℕ} (ε : ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (t : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ε * jetLaplacian (coordJet (B t) Y x) =
      (∑ i, ∑ j, epiCoeffMatrix ε B t x i j * fderiv ℝ (fderiv ℝ Y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)) +
      fderiv ℝ Y x (epiCoeffDrift ε B t x) := by
  have h1 : (coordJet (B t) Y x).1 = (coordJet (B t) (fun _ => 0) x).1 := rfl
  have h2 : jetChristoffel (coordJet (B t) Y x) =
      jetChristoffel (coordJet (B t) (fun _ => 0) x) := rfl
  have h3 : ∀ k, (coordJet (B t) Y x).2.2.1 k =
      fderiv ℝ Y x (EuclideanSpace.basisFun (Fin d) ℝ k) := fun k => by simp [coordJet]
  have h4 : ∀ a b, (coordJet (B t) Y x).2.2.2 a b = fderiv ℝ (fderiv ℝ Y) x
      (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ b) :=
    fun a b => by simp [coordJet, iteratedFDeriv_two_apply]
  simp only [jetLaplacian, jetHess, h1, h2, h3, h4]
  unfold epiCoeffMatrix epiCoeffDrift
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.smul_apply]
  exact sum_jet_algebra ε _ _ _ _

/-- The equation `∂_σ w = ε jetLaplacian + c w` in `cylinderOperator` form. -/
theorem cylinderOperator_eq_of_hasDerivAt {d : ℕ} {ε a b : ℝ} (hab : a < b)
    (B : ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (c w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : t ∈ Icc a b)
    (x : EuclideanSpace ℝ (Fin d))
    (h : HasDerivAt (fun τ => w (τ, x))
      (ε * jetLaplacian (coordJet (B t) (fun z => w (t, z)) x) + c (t, x) * w (t, x)) t) :
    cylinderOperator a b (EuclideanSpace.basisFun (Fin d) ℝ) (epiCoeffMatrix ε B)
      (epiCoeffDrift ε B) (fun s y => w (s, y)) t x = c (t, x) * w (t, x) := by
  unfold cylinderOperator
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht), epsilon_jetLaplacian_eq]
  ring

/-! ## Time reversal -/

/-- The time flip `(σ, q) ↦ (-σ, q)`. -/
def timeFlip (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ℝ × V) ≃ₗᵢ[ℝ] (ℝ × V) where
  toLinearEquiv := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ V)
  norm_map' := fun q => by simp [Prod.norm_def]

section TimeFlip

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem timeFlip_apply (q : ℝ × V) : timeFlip V q = (-q.1, q.2) := rfl

theorem timeFlip_mem {η : ℝ} {S : Set V} {q : ℝ × V} :
    timeFlip V q ∈ Ioo (-η) η ×ˢ S ↔ q ∈ Ioo (-η) η ×ˢ S := by
  simp only [timeFlip_apply, mem_prod, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

theorem timeFlip_image_subset {η : ℝ} {S : Set V} {Q : Set (ℝ × V)}
    (hQ : Q ⊆ Ioo (-η) η ×ˢ S) : timeFlip V '' Q ⊆ Ioo (-η) η ×ˢ S := by
  rintro _ ⟨q, hq, rfl⟩
  exact timeFlip_mem.2 (hQ hq)

/-- Uniform smoothness on a symmetric window survives the time flip. -/
theorem EventuallyUniformlySmoothOn.comp_timeFlip {η : ℝ} {S : Set V} {F : ℕ → ℝ × V → ℝ}
    (h : EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ S) F) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ S) (fun n q => F n (timeFlip V q)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with n hn
    exact hn.comp (timeFlip V).contDiff.contDiffOn fun q hq => timeFlip_mem.2 hq
  · intro Q hQ hQW m
    obtain ⟨C, hC⟩ := h.2 (timeFlip V '' Q) (hQ.image (timeFlip V).continuous)
      (timeFlip_image_subset hQW) m
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn x hx
    have he := (timeFlip V).norm_iteratedFDeriv_comp_right (F n) x m
    rw [show (fun q => F n (timeFlip V q)) = F n ∘ timeFlip V from rfl, he]
    exact hn _ ⟨x, hx, rfl⟩

end TimeFlip

/-- Uniform smoothness survives negation. -/
theorem EventuallyUniformlySmoothOn.neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} {F : ℕ → V → ℝ} (h : EventuallyUniformlySmoothOn W F) :
    EventuallyUniformlySmoothOn W (fun n q => -F n q) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [h.1] with n hn
    exact hn.neg
  · obtain ⟨C, hC⟩ := h.2 Q hQ hQW m
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn x hx
    rw [show (fun q => -F n q) = -(F n) from rfl, iteratedFDeriv_neg_apply, norm_neg]
    exact hn x hx

/-- A cylinder `[t₀ - 2h, t₀ + h] × B̄(x₀, 2R)` around a point of the window. -/
theorem exists_window_cylinder {d : ℕ} {η : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {q₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q₀ ∈ Ioo (-η) η ×ˢ U) :
    ∃ h R : ℝ, 0 < h ∧ 0 < R ∧ -η < q₀.1 - 2 * h ∧ q₀.1 + h < η ∧
      closedBall q₀.2 (2 * R) ⊆ U := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU q₀.2 hq.2
  have h1 := hq.1.1
  have h2 := hq.1.2
  refine ⟨min ((q₀.1 + η) / 3) ((η - q₀.1) / 2), ρ / 4,
    lt_min (by linarith) (by linarith), by linarith, ?_, ?_,
    (closedBall_subset_ball (by linarith)).trans hball⟩
  · linarith [min_le_left ((q₀.1 + η) / 3) ((η - q₀.1) / 2)]
  · linarith [min_le_right ((q₀.1 + η) / 3) ((η - q₀.1) / 2)]

/-! ## Full jets from finitely many mixed jets -/

/-- Uniform bounds for the mixed jets `∂_x^j ∂_t^k` with `k + j ≤ n` give a uniform bound for
the full `n`-th space-time within-jet. Adapted from
`RicciFlow.Analysis.Calculus.Compactness.exists_uniform_full_jet_bound_of_mixed` (Bennett
Chow, Codex-assisted), whose hypothesis asks for every mixed order; the recursion only uses
the orders `k + j ≤ n`. -/
theorem exists_full_jet_bound_of_mixed_le {E F α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : Set ℝ} {U : Set E} {S : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (hS : S ⊆ J ×ˢ U) (f : α → ℝ → E → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (J ×ˢ U)) (n : ℕ)
    (hbound : ∀ k j, k + j ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin k (fun t => f i t y) J p.1) p.2‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p‖ ≤ B := by
  let H (v : ℝ → E → F) (k j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun t => v t y) J p.1) p.2
  let (j : ℕ) : NormedAddCommGroup ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let (j : ℕ) : NormedSpace ℝ ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedSpace
  let T (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×j]→L[ℝ] F)
      (ContinuousLinearMap.fst ℝ ℝ E)
  let X (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E (E [×j]→L[ℝ] F)).flip
      (ContinuousLinearMap.snd ℝ ℝ E)).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : UniqueDiffOn ℝ (J ×ˢ U) := hJ.prod hU.uniqueDiffOn
  have hs (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : ContDiffOn ℝ ∞ (H v k j) (J ×ˢ U) :=
    DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => iteratedDerivWithin k (fun s => v s y) J t) hU
      (DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn hJ hU hv k) j
  have hd (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : EqOn (fderivWithin ℝ (H v k j) (J ×ˢ U))
      (fun p => T j (H v (k + 1) j p) + X j (H v k (j + 1) p)) (J ×ˢ U) := by
    intro p hp
    exact RicciFlow.Analysis.Calculus.fderivWithin_mixed_jet hJ hacc hU hv k j hp
  have hsucc (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (m k j : ℕ) (p : ℝ × E) (hp : p ∈ J ×ˢ U) :
      iteratedFDerivWithin ℝ (m + 1) (H v k j) (J ×ˢ U) p =
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm
          ((T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v (k + 1) j) (J ×ˢ U) p) +
          (X j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v k (j + 1)) (J ×ˢ U) p)) := by
    exact RicciFlow.Analysis.Calculus.iteratedFDerivWithin_succ_of_linear_decomposition hu
      (H v k j) (H v (k + 1) j) (H v k (j + 1)) (T j) (X j) m hp
      ((hs v hv (k + 1) j p hp).of_le (by exact_mod_cast le_top))
      ((hs v hv k (j + 1) p hp).of_le (by exact_mod_cast le_top)) (hd v hv k j)
  have hall (m : ℕ) : ∀ k j, k + j + m ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ m (H (f i) k j) (J ×ˢ U) p‖ ≤ B := by
    induction m with
    | zero =>
      intro k j hkj
      obtain ⟨B, hB, hb⟩ := hbound k j (by omega)
      refine ⟨B, hB, ?_⟩
      intro i p hp
      change ‖(continuousMultilinearCurryFin0 ℝ (ℝ × E)
        (E [×j]→L[ℝ] F)).symm (H (f i) k j p)‖ ≤ B
      rw [(continuousMultilinearCurryFin0 ℝ (ℝ × E) (E [×j]→L[ℝ] F)).symm.norm_map]
      exact hb i p hp
    | succ m ih =>
      intro k j hkj
      obtain ⟨Bt, hBt, hbt⟩ := ih (k + 1) j (by omega)
      obtain ⟨Bx, hBx, hbx⟩ := ih k (j + 1) (by omega)
      refine ⟨‖T j‖ * Bt + ‖X j‖ * Bx,
        add_nonneg (mul_nonneg (norm_nonneg _) hBt) (mul_nonneg (norm_nonneg _) hBx), ?_⟩
      intro i p hp
      rw [hsucc (f i) (hf i) m k j p (hS hp),
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm.norm_map]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hbt i p hp) (norm_nonneg _)))
        ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          (mul_le_mul_of_nonneg_left (hbx i p hp) (norm_nonneg _))))
  let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨B, hB, hb⟩ := hall n 0 0 (by omega)
  refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  intro i p hp
  have hid : L.compContinuousMultilinearMap
      (iteratedFDerivWithin ℝ n (H (f i) 0 0) (J ×ˢ U) p) =
        iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p := by
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs (f i) (hf i) 0 0 p (hS hp)).of_le (by exact_mod_cast le_top)) hu (hS hp) le_rfl]
    rfl
  rw [← hid]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hb i p hp) (norm_nonneg _))

/-! ## Mixed jets from full jets -/

section MixedFromFull

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A spatial derivative is a component of the within-derivative on a cylinder. -/
theorem fderiv_slice_eq_fderivWithin {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : DifferentiableOn ℝ f (J ×ˢ U))
    {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 =
      (fderivWithin ℝ f (J ×ˢ U) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (((hf p hp).hasFDerivWithinAt.comp (s := U) (t := J ×ˢ U) p.2
    hi.hasFDerivWithinAt (fun y hy => ⟨hp.1, hy⟩)).hasFDerivAt
      (hU.mem_nhds hp.2)).fderiv

/-- A within-time derivative is a component of the within-derivative on a cylinder. -/
theorem derivWithin_slice_eq_fderivWithin {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    {f : ℝ × E → F} (hf : DifferentiableOn ℝ f (J ×ˢ U))
    {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    derivWithin (fun t => f (t, p.2)) J p.1 =
      fderivWithin ℝ f (J ×ˢ U) p (1, 0) := by
  have hi : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1, 0) : ℝ × E) J p.1 :=
    (hasDerivWithinAt_id p.1 J).prodMk (hasDerivWithinAt_const p.1 J p.2)
  exact ((hf p hp).hasFDerivWithinAt.comp_hasDerivWithinAt (t := J ×ˢ U) p.1 hi
    (fun t ht => ⟨ht, hp.2⟩)).derivWithin (hJ p.1 hp.1)

/-- Composition with a continuous linear map multiplies within-jets by at most its norm. -/
theorem norm_iteratedFDerivWithin_clm_comp_le {Z G H : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s : Set Z} (hs : UniqueDiffOn ℝ s) {g : Z → G}
    (hg : ContDiffOn ℝ ∞ g s) (L : G →L[ℝ] H) {p : Z} (hp : p ∈ s) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (fun z => L (g z)) s p‖ ≤
      ‖L‖ * ‖iteratedFDerivWithin ℝ k g s p‖ := by
  rw [show (fun z => L (g z)) = L ∘ g from rfl,
    L.iteratedFDerivWithin_comp_left ((hg p hp).of_le (by exact_mod_cast le_top)) hs hp le_rfl]
  exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _

/-- Uniform bounds for the full within-jets of order `≤ q + r` give a uniform bound for the
mixed jet `∂_x^r ∂_t^q` (time derivatives within `J`). The bound version of
`RicciFlow.Analysis.Calculus.Compactness.tendstoUniformlyOn_mixed_jets_of_full_within_jets`
(Bennett Chow, Codex-assisted), following its proof. -/
theorem exists_mixed_jet_bound_of_full {α : Type*} {J : Set ℝ} {U : Set E}
    {S : Set (ℝ × E)} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hS : S ⊆ J ×ˢ U)
    (f : α → ℝ × E → F) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (J ×ˢ U)) (q r : ℕ)
    (hb : ∀ k ≤ q + r, ∃ B : ℝ, ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ k (f i) (J ×ˢ U) p‖ ≤ B) :
    ∃ B : ℝ, ∀ i, ∀ p ∈ S, ‖iteratedFDeriv ℝ r
      (fun y => iteratedDerivWithin q (fun t => f i (t, y)) J p.1) p.2‖ ≤ B := by
  have hs : UniqueDiffOn ℝ (J ×ˢ U) := hJ.prod hU.uniqueDiffOn
  let T (v : ℝ × E → F) (j : ℕ) (p : ℝ × E) :=
    iteratedDerivWithin j (fun t => v (t, p.2)) J p.1
  have hTs (v : ℝ × E → F) (hv : ContDiffOn ℝ ∞ v (J ×ˢ U)) (j : ℕ) :
      ContDiffOn ℝ ∞ (T v j) (J ×ˢ U) :=
    DifferentialGeometry.Analysis.time_iteratedDerivWithin_contDiffOn
      (G := fun t y => v (t, y)) hJ hU hv j
  have hT : ∀ j k, k + j ≤ q + r → ∃ B : ℝ, ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ k (T (f i) j) (J ×ˢ U) p‖ ≤ B := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain ⟨B, hB⟩ := hb k (by omega)
      exact ⟨B, fun i p hp => by simpa [T] using hB i p hp⟩
    | succ j ih =>
      intro k hk
      obtain ⟨B, hB⟩ := ih (k + 1) (by omega)
      let L₁ : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)
      refine ⟨‖L₁‖ * B, fun i p hp => ?_⟩
      have heq : EqOn (T (f i) (j + 1))
          (fun p => L₁ (fderivWithin ℝ (T (f i) j) (J ×ˢ U) p)) (J ×ˢ U) := by
        intro p hp
        simp only [T, iteratedDerivWithin_succ]
        exact derivWithin_slice_eq_fderivWithin hJ
          ((hTs (f i) (hf i) j).differentiableOn (by simp)) hp
      rw [iteratedFDerivWithin_congr heq (hS hp) k]
      calc _ ≤ ‖L₁‖ * ‖iteratedFDerivWithin ℝ k
            (fderivWithin ℝ (T (f i) j) (J ×ˢ U)) (J ×ˢ U) p‖ :=
            norm_iteratedFDerivWithin_clm_comp_le hs
              ((hTs (f i) (hf i) j).fderivWithin (m := ∞) hs (by simp)) L₁ (hS hp) k
        _ = ‖L₁‖ * ‖iteratedFDerivWithin ℝ (k + 1) (T (f i) j) (J ×ˢ U) p‖ := by
            rw [norm_iteratedFDerivWithin_fderivWithin hs (hS hp)]
        _ ≤ ‖L₁‖ * B := mul_le_mul_of_nonneg_left (hB i p hp) (norm_nonneg _)
  let X (v : ℝ × E → F) (j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => T v q (p.1, y)) p.2
  have hXs (v : ℝ × E → F) (hv : ContDiffOn ℝ ∞ v (J ×ˢ U)) (j : ℕ) :
      ContDiffOn ℝ ∞ (X v j) (J ×ˢ U) :=
    DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => T v q (t, y)) hU (hTs v hv q) j
  have hX : ∀ j k, k + j ≤ r → ∃ B : ℝ, ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ k (X (f i) j) (J ×ˢ U) p‖ ≤ B := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain ⟨B, hB⟩ := hT q k (by omega)
      let L₀ : F →L[ℝ] (E [×0]→L[ℝ] F) :=
        (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine ⟨‖L₀‖ * B, fun i p hp => ?_⟩
      have hX0 : X (f i) 0 = fun p => L₀ (T (f i) q p) := rfl
      rw [hX0]
      exact (norm_iteratedFDerivWithin_clm_comp_le hs (hTs (f i) (hf i) q) L₀ (hS hp) k).trans
        (mul_le_mul_of_nonneg_left (hB i p hp) (norm_nonneg _))
    | succ j ih =>
      intro k hk
      obtain ⟨B, hB⟩ := ih (k + 1) (by omega)
      let L₂ := (ContinuousLinearMap.compL ℝ E (ℝ × E) (E [×j]→L[ℝ] F)).flip
        (ContinuousLinearMap.inr ℝ ℝ E)
      let L₃ := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine ⟨‖L₃.comp L₂‖ * B, fun i p hp => ?_⟩
      have heq : EqOn (X (f i) (j + 1))
          (fun p => (L₃.comp L₂) (fderivWithin ℝ (X (f i) j) (J ×ˢ U) p)) (J ×ˢ U) := by
        intro p hp
        change L₃ (fderiv ℝ (fun y => X (f i) j (p.1, y)) p.2) = _
        rw [fderiv_slice_eq_fderivWithin hU ((hXs (f i) (hf i) j).differentiableOn (by simp))
          hp]
        rfl
      rw [iteratedFDerivWithin_congr heq (hS hp) k]
      calc _ ≤ ‖L₃.comp L₂‖ * ‖iteratedFDerivWithin ℝ k
            (fderivWithin ℝ (X (f i) j) (J ×ˢ U)) (J ×ˢ U) p‖ :=
            norm_iteratedFDerivWithin_clm_comp_le hs
              ((hXs (f i) (hf i) j).fderivWithin (m := ∞) hs (by simp)) _ (hS hp) k
        _ = ‖L₃.comp L₂‖ * ‖iteratedFDerivWithin ℝ (k + 1) (X (f i) j) (J ×ˢ U) p‖ := by
            rw [norm_iteratedFDerivWithin_fderivWithin hs (hS hp)]
        _ ≤ ‖L₃.comp L₂‖ * B := mul_le_mul_of_nonneg_left (hB i p hp) (norm_nonneg _)
  obtain ⟨B, hB⟩ := hX r 0 (by omega)
  refine ⟨B, fun i p hp => ?_⟩
  have h := hB i p hp
  rw [norm_iteratedFDerivWithin_zero] at h
  exact h

end MixedFromFull

/-! ## Uniform smoothness bookkeeping -/

/-- Uniform smoothness passes to a subset. -/
theorem EventuallyUniformlySmoothOn.mono_set {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W W' : Set V} {F : ℕ → V → ℝ}
    (h : EventuallyUniformlySmoothOn W' F) (hW : W ⊆ W') :
    EventuallyUniformlySmoothOn W F :=
  ⟨h.1.mono fun _ hn => hn.mono hW, fun Q hQ hQW m => h.2 Q hQ (hQW.trans hW) m⟩

/-- Uniform smoothness on an open set survives multiplication by a constant. -/
theorem EventuallyUniformlySmoothOn.const_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} (hW : IsOpen W) {F : ℕ → V → ℝ}
    (h : EventuallyUniformlySmoothOn W F) (κ : ℝ) :
    EventuallyUniformlySmoothOn W (fun n q => κ * F n q) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [h.1] with n hn
    exact contDiffOn_const.mul hn
  · obtain ⟨C, hC⟩ := h.2 Q hQ hQW m
    refine ⟨|κ| * C, ?_⟩
    filter_upwards [hC, h.1] with n hn hsm x hx
    have hat : ContDiffAt ℝ m (F n) x :=
      (hsm.contDiffAt (hW.mem_nhds (hQW hx))).of_le (by exact_mod_cast le_top)
    rw [show (fun q => κ * F n q) = κ • F n from rfl, iteratedFDeriv_const_smul_apply hat,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hn x hx) (abs_nonneg κ)

/-- Finitely many eventual bounds give one eventual bound. -/
theorem exists_eventual_bound_finset {ι X : Type*} (s : Finset ι) (S : Set X)
    (φ : ι → ℕ → X → ℝ) (h : ∀ i ∈ s, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ x ∈ S, φ i n x ≤ B) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i ∈ s, ∀ x ∈ S, φ i n x ≤ B := by
  classical
  choose! B hB using h
  refine ⟨∑ i ∈ s, max (B i) 0, ?_⟩
  filter_upwards [(Filter.eventually_all_finset s).2 hB] with n hn i hi x hx
  exact (hn i hi x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (B i) 0) (fun _ _ => le_max_right _ _) hi))

/-- Eventual mixed-jet bounds on a cylinder inside an open set of uniform smoothness. -/
theorem eventual_mixed_bound_of_uniformlySmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (ℝ × E)} (hW : IsOpen W) {F : ℕ → ℝ × E → ℝ}
    (h : EventuallyUniformlySmoothOn W F) {a b R : ℝ} {x₀ : E} (hab : a < b)
    (hcyl : Icc a b ×ˢ closedBall x₀ R ⊆ W) (q r : ℕ)
    (hQ : IsCompact (Icc a b ×ˢ closedBall x₀ R)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ p ∈ Icc a b ×ˢ ball x₀ R, ‖iteratedFDeriv ℝ r
      (fun y => iteratedDerivWithin q (fun t => F n (t, y)) (Icc a b) p.1) p.2‖ ≤ B := by
  choose C hC using fun k => h.2 _ hQ hcyl k
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (q + r + 1),
      ∀ x ∈ Icc a b ×ˢ closedBall x₀ R, ‖iteratedFDeriv ℝ k (F n) x‖ ≤ C k :=
    (Filter.eventually_all_finset _).2 fun k _ => hC k
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hall.and h.1)
  have hsub : Icc a b ×ˢ ball x₀ R ⊆ W :=
    (Set.prod_mono subset_rfl ball_subset_closedBall).trans hcyl
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨B, hB⟩ := exists_mixed_jet_bound_of_full hJ isOpen_ball subset_rfl
    (fun i : {n : ℕ // N ≤ n} => F i.1) (fun i => (hN i.1 i.2).2.mono hsub) q r
    (fun k hk => ⟨C k, fun i p hp => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hJ.prod isOpen_ball.uniqueDiffOn)
        (((hN i.1 i.2).2.contDiffAt (hW.mem_nhds (hsub hp))).of_le
          (by exact_mod_cast le_top)) hp]
      exact (hN i.1 i.2).1 k (Finset.mem_range.2 (by omega)) p
        ⟨hp.1, ball_subset_closedBall hp.2⟩⟩)
  exact ⟨B, (eventually_ge_atTop N).mono fun n hn p hp => hB ⟨n, hn⟩ p hp⟩

/-- Pointwise equal families have the same uniform smoothness. -/
theorem EventuallyUniformlySmoothOn.congr {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} {F F' : ℕ → V → ℝ} (h : EventuallyUniformlySmoothOn W F)
    (hF : ∀ n q, F n q = F' n q) : EventuallyUniformlySmoothOn W F' := by
  have : F = F' := funext fun n => funext fun q => hF n q
  rwa [← this]

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set V}

/-- Uniform smoothness on an open set survives addition. -/
theorem EventuallyUniformlySmoothOn.add (hW : IsOpen W) {F G : ℕ → V → ℝ}
    (hF : EventuallyUniformlySmoothOn W F) (hG : EventuallyUniformlySmoothOn W G) :
    EventuallyUniformlySmoothOn W (fun n q => F n q + G n q) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hG.1] with n h1 h2
    exact h1.add h2
  · obtain ⟨CF, hCF⟩ := hF.2 Q hQ hQW m
    obtain ⟨CG, hCG⟩ := hG.2 Q hQ hQW m
    refine ⟨CF + CG, ?_⟩
    filter_upwards [hCF, hCG, hF.1, hG.1] with n h1 h2 hf hg x hx
    have hn := hW.mem_nhds (hQW hx)
    rw [show (fun q => F n q + G n q) = F n + G n from rfl,
      iteratedFDeriv_add_apply ((hf.contDiffAt hn).of_le (by exact_mod_cast le_top))
        ((hg.contDiffAt hn).of_le (by exact_mod_cast le_top))]
    exact (norm_add_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))

/-- Uniform smoothness on an open set survives subtraction. -/
theorem EventuallyUniformlySmoothOn.sub (hW : IsOpen W) {F G : ℕ → V → ℝ}
    (hF : EventuallyUniformlySmoothOn W F) (hG : EventuallyUniformlySmoothOn W G) :
    EventuallyUniformlySmoothOn W (fun n q => F n q - G n q) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hG.1] with n h1 h2
    exact h1.sub h2
  · obtain ⟨CF, hCF⟩ := hF.2 Q hQ hQW m
    obtain ⟨CG, hCG⟩ := hG.2 Q hQ hQW m
    refine ⟨CF + CG, ?_⟩
    filter_upwards [hCF, hCG, hF.1, hG.1] with n h1 h2 hf hg x hx
    have hn := hW.mem_nhds (hQW hx)
    rw [show (fun q => F n q - G n q) = F n - G n from rfl,
      iteratedFDeriv_sub_apply ((hf.contDiffAt hn).of_le (by exact_mod_cast le_top))
        ((hg.contDiffAt hn).of_le (by exact_mod_cast le_top))]
    exact (norm_sub_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))

/-- Uniform smoothness on an open set survives multiplication (Leibniz). -/
theorem EventuallyUniformlySmoothOn.mul (hW : IsOpen W) {F G : ℕ → V → ℝ}
    (hF : EventuallyUniformlySmoothOn W F) (hG : EventuallyUniformlySmoothOn W G) :
    EventuallyUniformlySmoothOn W (fun n q => F n q * G n q) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hG.1] with n h1 h2
    exact h1.mul h2
  · choose CF hCF using fun i => hF.2 Q hQ hQW i
    choose CG hCG using fun i => hG.2 Q hQ hQW i
    refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |CF i| * |CG (m - i)|, ?_⟩
    have hall1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (m + 1), ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ i (F n) x‖ ≤ CF i :=
      (Filter.eventually_all_finset _).2 fun i _ => hCF i
    have hall2 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (m + 1), ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ i (G n) x‖ ≤ CG i :=
      (Filter.eventually_all_finset _).2 fun i _ => hCG i
    filter_upwards [hall1, hall2, hF.1, hG.1] with n h1 h2 hf hg x hx
    rw [← iteratedFDerivWithin_of_isOpen m hW (hQW hx)]
    refine (norm_iteratedFDerivWithin_mul_le hf hg hW.uniqueDiffOn (hQW hx)
      (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [iteratedFDerivWithin_of_isOpen i hW (hQW hx),
      iteratedFDerivWithin_of_isOpen (m - i) hW (hQW hx)]
    have hi' := Finset.mem_range.1 hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((h1 i hi x hx).trans (le_abs_self _))
      (Nat.cast_nonneg _)) ((h2 (m - i) (Finset.mem_range.2 (by omega)) x hx).trans
        (le_abs_self _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

/-- Uniform smoothness on an open set survives finite sums. -/
theorem EventuallyUniformlySmoothOn.sum (hW : IsOpen W) {ι : Type*} (s : Finset ι)
    {F : ι → ℕ → V → ℝ} (h : ∀ i ∈ s, EventuallyUniformlySmoothOn W (F i)) :
    EventuallyUniformlySmoothOn W (fun n q => ∑ i ∈ s, F i n q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact eventuallyUniformlySmoothOn_zero W
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hW
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Algebra

/-- The contraction `G^{ab} Γ^k_ab` of a family of coordinate jets is uniformly smooth when
the entries of `G⁻¹` and of `∂G` are. -/
theorem christoffelContraction_uniformlySmooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} (hW : IsOpen W) {d : ℕ} (D : ℕ → V → CoordJet d)
    (hG : ∀ a b, EventuallyUniformlySmoothOn W (fun n q => (D n q).1⁻¹ a b))
    (hD : ∀ l a b, EventuallyUniformlySmoothOn W (fun n q => (D n q).2.1 l a b)) (k : Fin d) :
    EventuallyUniformlySmoothOn W
      (fun n q => ∑ a, ∑ b, (D n q).1⁻¹ a b * jetChristoffel (D n q) k a b) := by
  unfold jetChristoffel
  refine EventuallyUniformlySmoothOn.sum hW _ fun a _ => EventuallyUniformlySmoothOn.sum hW _
    fun b _ => (hG a b).mul hW (EventuallyUniformlySmoothOn.sum hW _ fun l _ =>
      (hG k l).mul hW ?_)
  refine ((((hD a b l).add hW (hD b a l)).sub hW (hD l a b)).const_mul hW (1 / 2)).congr ?_
  intro n q
  ring

/-! ## The first derivatives of the metric -/

/-- Uniform smoothness passes to a family agreeing eventually on an open set. -/
theorem EventuallyUniformlySmoothOn.congr_eventually {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} (hW : IsOpen W) {F F' : ℕ → V → ℝ}
    (h : EventuallyUniformlySmoothOn W F) (heq : ∀ᶠ n in atTop, ∀ q ∈ W, F n q = F' n q) :
    EventuallyUniformlySmoothOn W F' := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [h.1, heq] with n hn he
    exact hn.congr fun q hq => (he q hq).symm
  · obtain ⟨C, hC⟩ := h.2 Q hQ hQW m
    refine ⟨C, ?_⟩
    filter_upwards [hC, heq] with n hn he x hx
    have hev : F n =ᶠ[𝓝 x] F' n :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds (hQW hx)) he
    rw [← (hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact hn x hx

/-- Uniform smoothness on an open set passes to a directional derivative. -/
theorem EventuallyUniformlySmoothOn.fderiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Set V} (hW : IsOpen W) {G : ℕ → V → ℝ}
    (h : EventuallyUniformlySmoothOn W G) (v : V) :
    EventuallyUniformlySmoothOn W (fun n q => fderiv ℝ (G n) q v) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [h.1] with n hn
    exact (hn.fderiv_of_isOpen hW (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  · obtain ⟨C, hC⟩ := h.2 Q hQ hQW (m + 1)
    let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    refine ⟨‖L‖ * C, ?_⟩
    filter_upwards [hC, h.1] with n hn hsm x hx
    have hd : ContDiffAt ℝ m (fderiv ℝ (G n)) x :=
      ((hsm.fderiv_of_isOpen hW (m := ∞) (by exact_mod_cast le_top)).contDiffAt
        (hW.mem_nhds (hQW hx))).of_le (by exact_mod_cast le_top)
    rw [show (fun q => fderiv ℝ (G n) q v) = L ∘ fderiv ℝ (G n) from rfl,
      L.iteratedFDeriv_comp_left hd le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _)

/-- Uniform smoothness of a four-variable family restricts to the slice
`(σ, z) ↦ (σ, z, u, u')`. -/
theorem EventuallyUniformlySmoothOn.comp_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (ℝ × E × E × E)} (hO : IsOpen O) {F : ℕ → ℝ × E × E × E → ℝ}
    (h : EventuallyUniformlySmoothOn O F) {W : Set (ℝ × E)} (hW : IsOpen W) (u u' : E)
    (hWO : ∀ q ∈ W, (q.1, q.2, u, u') ∈ O) :
    EventuallyUniformlySmoothOn W (fun n q => F n (q.1, q.2, u, u')) := by
  have hι : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1, q.2, u, u')) := by fun_prop
  refine ⟨?_, fun K hK hKW m => ?_⟩
  · filter_upwards [h.1] with n hn
    exact hn.comp hι.contDiffOn hWO
  · obtain ⟨C, -, hC⟩ := exists_uniform_mul_comp_jet_bound (P := Unit) m hW hO
      (fun _ _ => (1 : ℝ)) (fun _ q => (q.1, q.2, u, u')) (fun _ => contDiffOn_const)
      (fun _ => hι.contDiffOn.of_le (by exact_mod_cast le_top)) (fun _ => hWO)
      (fun q _ => ((contDiff_const (c := (1 : ℝ))).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).comp continuous_snd |>.continuousOn)
      (fun q _ => (hι.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        continuous_snd |>.continuousOn) hK hKW
    have hKc : IsCompact ((fun z : Unit × (ℝ × E) => (z.2.1, z.2.2, u, u')) ''
        (univ ×ˢ K)) := (isCompact_univ.prod hK).image (by fun_prop)
    have hKO : (fun z : Unit × (ℝ × E) => (z.2.1, z.2.2, u, u')) '' (univ ×ˢ K) ⊆ O := by
      rintro _ ⟨z, hz, rfl⟩
      exact hWO z.2 (hKW hz.2)
    choose D hD using fun q => h.2 _ hKc hKO q
    refine ⟨C * ∑ q ∈ Finset.range (m + 1), |D q|, ?_⟩
    have hall : ∀ᶠ n in atTop, ∀ q ∈ Finset.range (m + 1), ∀ y ∈
        (fun z : Unit × (ℝ × E) => (z.2.1, z.2.2, u, u')) '' (univ ×ˢ K),
        ‖iteratedFDeriv ℝ q (F n) y‖ ≤ D q :=
      (Filter.eventually_all_finset _).2 fun q _ => hD q
    filter_upwards [hall, h.1] with n hn hsm x hx
    have hb := hC (F n) (hsm.of_le (by exact_mod_cast le_top))
      (∑ q ∈ Finset.range (m + 1), |D q|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun y hy q hq => (hn q (Finset.mem_range.2 (by omega)) y hy).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |D q|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))))
      () x hx m le_rfl
    simpa only [one_mul] using hb

/-- A directional derivative of a bilinear-form valued map, evaluated, is the directional
derivative of the evaluated map. -/
theorem fderiv_bilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B' : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} (hB : DifferentiableAt ℝ B' z) (u u₁ u₂ : E) :
    fderiv ℝ B' z u u₁ u₂ = fderiv ℝ (fun z' => B' z' u₁ u₂) z u := by
  have h1 := hB.hasFDerivAt.clm_apply (hasFDerivAt_const u₁ z)
  have h2 := h1.clm_apply (hasFDerivAt_const u₂ z)
  rw [h2.fderiv]
  simp

/-- **The first derivatives of the metric are uniformly smooth.** `B i σ` is smooth as a
bilinear-form valued map (`contDiffOn_clm_apply`), so `(D_z B i σ) z e_l e_a e_b` is the
directional derivative `(0, e_l)` of `(σ, z) ↦ B i σ z e_a e_b`, a slice of the scalar
function. -/
theorem euclideanMetricDerivSmooth {d : ℕ} : EuclideanMetricDerivSmoothStatement d := by
  intro B η U W hU hW hWsub hB l a b
  have hO : IsOpen (Ioo (-η) η ×ˢ (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))))) := isOpen_Ioo.prod (hU.prod isOpen_univ)
  have hG := hB.comp_slice hO hW (basisVec a) (basisVec b)
    (fun q hq => ⟨(hWsub hq).1, (hWsub hq).2, mem_univ _⟩)
  refine (hG.fderiv_apply hW (0, basisVec l)).congr_eventually hW ?_
  filter_upwards [hB.1, hG.1] with n hn hGn q hq
  have hσ := (hWsub hq).1
  have hBs : ContDiffOn ℝ ∞ (B n q.1) U := by
    rw [contDiffOn_clm_apply]
    intro y
    rw [contDiffOn_clm_apply]
    intro y'
    have hcd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) => (q.1, z, y, y')) := by
      fun_prop
    exact hn.comp hcd.contDiffOn fun z hz => ⟨hσ, hz, mem_univ _⟩
  have hBd : DifferentiableAt ℝ (B n q.1) q.2 :=
    (hBs.contDiffAt (hU.mem_nhds (hWsub hq).2)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => B n p.1 p.2 (basisVec a) (basisVec b)) q :=
    (hGn.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  change fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      B n p.1 p.2 (basisVec a) (basisVec b)) q (0, basisVec l) =
    fderiv ℝ (B n q.1) q.2 (basisVec l) (basisVec a) (basisVec b)
  rw [fderiv_bilin_apply hBd]
  have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (q.1, z))
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hc : HasFDerivAt (fun z => B n q.1 z (basisVec a) (basisVec b))
      ((fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        B n p.1 p.2 (basisVec a) (basisVec b)) q).comp
        ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) q.2 :=
    (show HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        B n p.1 p.2 (basisVec a) (basisVec b)) (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          B n p.1 p.2 (basisVec a) (basisVec b)) q) (q.1, q.2) from hGd.hasFDerivAt).comp
      q.2 hι
  rw [hc.fderiv]
  rfl

/-- **The inverse metric is uniformly elliptic.** With `w = G⁻¹ z` and `v = Σ w_j e_j`:
`zᵀ G⁻¹ z = B(v, v) ≥ λ |w|²`, and `z_i = B(e_i, v)`, so `|z|² ≤ (d + 1) Λ² |w|²`. -/
theorem euclideanInverseMetricElliptic {d : ℕ} : EuclideanInverseMetricEllipticStatement d := by
  intro B η U Q _ hQ hQW hB hell
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Q ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1))
  have hK : IsCompact K :=
    (hQ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hKW : K ⊆ Ioo (-η) η ×ˢ (U ×ˢ univ) := by
    rintro _ ⟨⟨q, u, u'⟩, ⟨hq, -⟩, rfl⟩
    exact ⟨(hQW hq).1, (hQW hq).2, mem_univ _⟩
  obtain ⟨Λ, hΛ⟩ := hB.2 K hK hKW 0
  obtain ⟨lam, hlam, hev⟩ := hell Q hQ hQW
  have hΛ' : 0 < max Λ 1 := lt_max_of_lt_right one_pos
  refine ⟨lam / ((d + 1) * (max Λ 1) ^ 2),
    div_pos hlam (mul_pos (by positivity) (pow_pos hΛ' 2)), ?_⟩
  filter_upwards [hΛ, hev] with n hn hlamn q hq z
  have hbd : ∀ u u' : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 →
      |B n q.1 q.2 u u'| ≤ max Λ 1 := fun u u' hu hu' => by
    have h := hn (q.1, q.2, u, u') ⟨(q, u, u'),
      ⟨hq, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu'⟩, rfl⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hbd2 : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |B n q.1 q.2 u v| ≤ max Λ 1 * ‖v‖ := by
    intro u v hu
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 := hbd u (‖v‖⁻¹ • v) hu (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
      calc |B n q.1 q.2 u v| = ‖v‖ * (‖v‖⁻¹ * |B n q.1 q.2 u v|) := by
            field_simp
        _ ≤ ‖v‖ * max Λ 1 := mul_le_mul_of_nonneg_left h1 hvn.le
        _ = max Λ 1 * ‖v‖ := mul_comm _ _
  set M := (coordJet (B n q.1) (fun _ => 0) q.2).1 with hM
  have hdet : M.det ≠ 0 := coordJet_det_ne_zero fun v hv =>
    lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv) 2)) (hlamn q hq v)
  set w := M⁻¹.mulVec z with hw
  have hMw : M.mulVec w = z := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
  set v : EuclideanSpace ℝ (Fin d) := ∑ j, w j • basisVec j with hv
  have hvi : ∀ i, v i = w i := fun i => by
    simp [hv, Finset.sum_apply, Pi.single_apply]
  have hnv : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hvi]
  have hMij : ∀ i j, M i j = B n q.1 q.2 (basisVec i) (basisVec j) := fun i j => by
    simp [hM, coordJet]
  have hquad : B n q.1 q.2 v v = ∑ i, ∑ j, M i j * w i * w j := by
    simp only [hv, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMij, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hzi : ∀ i, z i = B n q.1 q.2 (basisVec i) v := by
    intro i
    rw [← hMw]
    simp only [Matrix.mulVec, dotProduct, hv, map_sum, map_smul, smul_eq_mul, hMij]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hz2 : ∑ i, z i ^ 2 ≤ (d + 1) * (max Λ 1) ^ 2 * ∑ i, w i ^ 2 := by
    have hX : 0 ≤ (max Λ 1) ^ 2 * ∑ i, w i ^ 2 := by positivity
    have hzb : ∀ i, z i ^ 2 ≤ (max Λ 1) ^ 2 * ∑ i, w i ^ 2 := fun i => by
      rw [hzi i, ← hnv]
      have h := hbd2 (basisVec i) v (by simp)
      calc B n q.1 q.2 (basisVec i) v ^ 2 = |B n q.1 q.2 (basisVec i) v| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (max Λ 1 * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (max Λ 1) ^ 2 * ‖v‖ ^ 2 := by ring
    calc ∑ i, z i ^ 2 ≤ ∑ _i : Fin d, (max Λ 1) ^ 2 * ∑ i, w i ^ 2 :=
          Finset.sum_le_sum fun i _ => hzb i
      _ = d * ((max Λ 1) ^ 2 * ∑ i, w i ^ 2) := by simp
      _ ≤ (d + 1) * ((max Λ 1) ^ 2 * ∑ i, w i ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = (d + 1) * (max Λ 1) ^ 2 * ∑ i, w i ^ 2 := by ring
  have hform : ∑ i, ∑ j, M⁻¹ i j * z i * z j = ∑ i, ∑ j, M i j * w i * w j := by
    calc ∑ i, ∑ j, M⁻¹ i j * z i * z j = ∑ i, z i * w i := by
          simp only [hw, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, (M.mulVec w) i * w i := by rw [hMw]
      _ = ∑ i, ∑ j, M i j * w i * w j := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpos : 0 < (d + 1 : ℝ) * (max Λ 1) ^ 2 := mul_pos (by positivity) (pow_pos hΛ' 2)
  calc lam / ((d + 1) * (max Λ 1) ^ 2) * ∑ i, z i ^ 2
      ≤ lam / ((d + 1) * (max Λ 1) ^ 2) * ((d + 1) * (max Λ 1) ^ 2 * ∑ i, w i ^ 2) :=
        mul_le_mul_of_nonneg_left hz2 (div_pos hlam hpos).le
    _ = lam * ‖v‖ ^ 2 := by rw [hnv]; field_simp
    _ ≤ B n q.1 q.2 v v := hlamn q hq v
    _ = _ := by rw [hquad, hform]

/-! ## The inverse metric -/

section InverseAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set V}

/-- A constant family is uniformly smooth. -/
theorem EventuallyUniformlySmoothOn.const (W : Set V) (c : ℝ) :
    EventuallyUniformlySmoothOn W (fun _ _ => c) := by
  refine ⟨Eventually.of_forall fun _ => contDiffOn_const,
    fun Q _ _ m => ⟨‖c‖, Eventually.of_forall fun n x _ => ?_⟩⟩
  change ‖iteratedFDeriv ℝ m (fun _ : V => c) x‖ ≤ ‖c‖
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hm.ne' c]
    simp

/-- Uniform smoothness on an open set survives finite products. -/
theorem EventuallyUniformlySmoothOn.prod (hW : IsOpen W) {ι : Type*} (s : Finset ι)
    {F : ι → ℕ → V → ℝ} (h : ∀ i ∈ s, EventuallyUniformlySmoothOn W (F i)) :
    EventuallyUniformlySmoothOn W (fun n q => ∏ i ∈ s, F i n q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact EventuallyUniformlySmoothOn.const W 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hW
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The determinant of a uniformly smooth matrix family is uniformly smooth. -/
theorem EventuallyUniformlySmoothOn.det (hW : IsOpen W) {d : ℕ}
    (M : ℕ → V → Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ a b, EventuallyUniformlySmoothOn W (fun n q => M n q a b)) :
    EventuallyUniformlySmoothOn W (fun n q => (M n q).det) := by
  refine (EventuallyUniformlySmoothOn.sum hW Finset.univ fun σ _ =>
    (EventuallyUniformlySmoothOn.prod hW Finset.univ fun i _ => h (σ i) i).const_mul hW
      ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr fun n q => ?_
  rw [Matrix.det_apply']

/-- The adjugate of a uniformly smooth matrix family is uniformly smooth. -/
theorem EventuallyUniformlySmoothOn.adjugate (hW : IsOpen W) {d : ℕ}
    (M : ℕ → V → Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ a b, EventuallyUniformlySmoothOn W (fun n q => M n q a b)) (i j : Fin d) :
    EventuallyUniformlySmoothOn W (fun n q => (M n q).adjugate i j) := by
  refine (EventuallyUniformlySmoothOn.det hW
    (fun n q => (M n q).updateRow j (Pi.single i 1)) fun a b => ?_).congr
      fun n q => (Matrix.adjugate_apply _ _ _).symm
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact EventuallyUniformlySmoothOn.const W _
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

/-- The reciprocal of a uniformly smooth family bounded below by `c₀ > 0` is uniformly
smooth (Faà di Bruno). -/
theorem EventuallyUniformlySmoothOn.inv (hW : IsOpen W) {f : ℕ → V → ℝ}
    (h : EventuallyUniformlySmoothOn W f) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ᶠ n in atTop, ∀ q ∈ W, c₀ ≤ f n q) :
    EventuallyUniformlySmoothOn W (fun n q => (f n q)⁻¹) := by
  have hT : IsOpen (Ioi (c₀ / 2)) := isOpen_Ioi
  have hTinv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi (c₀ / 2)) :=
    (contDiffOn_inv ℝ (𝕜' := ℝ)).mono fun y (hy : c₀ / 2 < y) =>
      ne_of_gt (lt_trans (by positivity) hy)
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [h.1, hpos] with n hn hp
    exact hn.inv fun q hq => (lt_of_lt_of_le hc₀ (hp q hq)).ne'
  · choose C hC using fun i => h.2 Q hQ hQW i
    let D : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |C i|
    have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    let Cg : ℝ := ∑ i ∈ Finset.range (m + 1), (Nat.factorial i : ℝ) * (c₀⁻¹) ^ (i + 1)
    refine ⟨(Nat.factorial m : ℝ) * Cg * D ^ m, ?_⟩
    have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (m + 1), ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ i (f n) x‖ ≤ C i :=
      (Filter.eventually_all_finset _).2 fun i _ => hC i
    filter_upwards [hall, h.1, hpos] with n hn hsm hp x hx
    have hxW := hQW hx
    have hmaps : MapsTo (f n) W (Ioi (c₀ / 2)) := fun q hq =>
      lt_of_lt_of_le (by linarith) (hp q hq)
    rw [← iteratedFDerivWithin_of_isOpen m hW hxW,
      show (fun q => (f n q)⁻¹) = Inv.inv ∘ f n from rfl]
    refine norm_iteratedFDerivWithin_comp_le hTinv hsm (by exact_mod_cast le_top)
      hT.uniqueDiffOn hW.uniqueDiffOn hmaps hxW (fun i hi => ?_) (fun i hi1 hi => ?_)
    · rw [iteratedFDerivWithin_of_isOpen i hT (hmaps hxW),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
      have hy : c₀ ≤ f n x := hp x hxW
      have hy0 : 0 < f n x := lt_of_lt_of_le hc₀ hy
      have hzp : f n x ^ (-1 - i : ℤ) = ((f n x)⁻¹) ^ (i + 1) := by
        rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          inv_pow]
      rw [hzp, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_natCast, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hy0]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => (Nat.factorial i : ℝ) * (c₀⁻¹) ^ (i + 1))
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega : i < m + 1)))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hc₀ hy) _) (Nat.cast_nonneg _)
    · rw [iteratedFDerivWithin_of_isOpen i hW hxW]
      calc ‖iteratedFDeriv ℝ i (f n) x‖ ≤ C i := hn i (Finset.mem_range.2 (by omega)) x hx
        _ ≤ |C i| := le_abs_self _
        _ ≤ D := by
          have := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega : i < m + 1))
          simp only [D]
          linarith
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

end InverseAlgebra

/-- **The inverse metric is uniformly smooth.** `G⁻¹ = (det G)⁻¹ adj G`; the entries of `G`
are slices of the scalar function, `det G` and `adj G` are polynomials in them, and
`det G ≥ λ^d` on `Q` (`pow_le_det_of_quadratic_lower`). -/
theorem euclideanInverseMetricSmooth {d : ℕ} : EuclideanInverseMetricSmoothStatement d := by
  intro B η U W Q hU hW hQ hWQ hQW hB hsymm hell
  have hO : IsOpen (Ioo (-η) η ×ˢ (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))))) := isOpen_Ioo.prod (hU.prod isOpen_univ)
  let M : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun n q => (coordJet (B n q.1) (fun _ => 0) q.2).1
  have hM : ∀ a b, EventuallyUniformlySmoothOn W (fun n q => M n q a b) := fun a b =>
    (hB.comp_slice hO hW (basisVec a) (basisVec b)
      (fun q hq => ⟨(hQW (hWQ hq)).1, (hQW (hWQ hq)).2, mem_univ _⟩)).congr
      fun n q => by simp [M, coordJet]
  obtain ⟨lam, hlam, hev⟩ := hell Q hQ hQW
  have hdet : ∀ᶠ n in atTop, ∀ q ∈ W, lam ^ d ≤ (M n q).det := by
    filter_upwards [hev, hsymm] with n hn hs q hq
    refine pow_le_det_of_quadratic_lower (M n q) (fun a b => by simp [M, coordJet, hs])
      hlam.le fun x => ?_
    have hx : x = ∑ a, x a • basisVec a := by
      simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
    have hxx : B n q.1 q.2 x x = ∑ a, ∑ b, x a * M n q a b * x b := by
      conv_lhs => rw [hx]
      exact bilin_sum_sum (B n q.1 q.2) (ContinuousLinearMap.id ℝ _) basisVec x
    rw [← hxx]
    exact hn q (hWQ hq) x
  intro a b
  refine ((((EventuallyUniformlySmoothOn.det hW M hM).inv hW (pow_pos hlam d) hdet).mul hW
    (EventuallyUniformlySmoothOn.adjugate hW M hM a b))).congr fun n q => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

/-- **The inverse metric statement, proved.** -/
theorem euclideanInverseMetric {d : ℕ} : EuclideanInverseMetricStatement d := by
  intro B η U W Q hU hW hQ hWQ hQW hB hsymm hell
  have hG := euclideanInverseMetricSmooth B η U W Q hU hW hQ hWQ hQW hB hsymm hell
  have hD := euclideanMetricDerivSmooth B η U W hU hW (hWQ.trans hQW) hB
  obtain ⟨ell, hell0, hev⟩ := euclideanInverseMetricElliptic B η U Q hU hQ hQW hB hell
  exact ⟨hG, christoffelContraction_uniformlySmooth hW
    (fun n q => coordJet (B n q.1) (fun _ => 0) q.2) hG hD, ell, hell0,
    hev.mono fun n hn q hq => hn q (hWQ hq)⟩

/-- **The coefficient bookkeeping, proved** from the inverse metric statement. -/
theorem euclideanCoefficientCylinder_of_inverseMetric {d : ℕ}
    (hInv : EuclideanInverseMetricStatement d) :
    EuclideanCoefficientCylinderStatement d := by
  intro B c η ε a b R U x₀ hU hε hab hR0 ha hb hR hB hsymm hell hc
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hU hR
  rw [cthickening_closedBall hδ.le hR0] at hth
  obtain ⟨δ', hδ'0, h1, h2, h3⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ (a + η) / 2 ∧
      δ' ≤ (η - b) / 2 :=
    ⟨min δ (min ((a + η) / 2) ((η - b) / 2)),
      lt_min hδ (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hWo : IsOpen (Ioo (a - δ') (b + δ') ×ˢ ball x₀ (R + δ')) :=
    isOpen_Ioo.prod isOpen_ball
  have hQW : Icc (a - δ') (b + δ') ×ˢ closedBall x₀ (R + δ') ⊆ Ioo (-η) η ×ˢ U :=
    Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      ((closedBall_subset_closedBall (by linarith)).trans hth)
  have hcyl : Icc a b ×ˢ closedBall x₀ R ⊆ Ioo (a - δ') (b + δ') ×ˢ ball x₀ (R + δ') :=
    Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (closedBall_subset_ball (by linarith))
  have hsub : Icc a b ×ˢ ball x₀ R ⊆ Ioo (a - δ') (b + δ') ×ˢ ball x₀ (R + δ') :=
    (Set.prod_mono subset_rfl ball_subset_closedBall).trans hcyl
  have hQc : IsCompact (Icc a b ×ˢ closedBall x₀ R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨hGinv, hGam, ell, hell0, hellW⟩ := hInv B η U _ _ hU hWo
    (isCompact_Icc.prod (isCompact_closedBall _ _))
    (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall) hQW hB hsymm hell
  have hcW := hc.mono_set
    ((Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall).trans hQW)
  have hA := fun l q => (hGinv l q).const_mul hWo ε
  have hS := fun k => (hGam k).const_mul hWo (-ε)
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let Lk : Fin d → ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := fun k =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ k)
  have hSsm : ∀ᶠ n in atTop, ∀ k, ContDiffOn ℝ ∞ (fun q => -ε * ∑ a, ∑ b,
      (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ a b *
        jetChristoffel (coordJet (B n q.1) (fun _ => 0) q.2) k a b)
      (Ioo (a - δ') (b + δ') ×ˢ ball x₀ (R + δ')) :=
    Filter.eventually_all.2 fun k => (hS k).1
  refine ⟨ε * ell, mul_pos hε hell0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun q => (hA l q).1).mono
      fun n hn l q => (hn l q).mono hsub
  · filter_upwards [hSsm] with n hn
    have h' : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, (-ε * ∑ a, ∑ b,
        (coordJet (B n q.1) (fun _ => 0) q.2).1⁻¹ a b *
          jetChristoffel (coordJet (B n q.1) (fun _ => 0) q.2) k a b) •
        EuclideanSpace.basisFun (Fin d) ℝ k) (Ioo (a - δ') (b + δ') ×ˢ ball x₀ (R + δ')) :=
      ContDiffOn.sum fun k _ =>
        (hn k).smul (contDiffOn_const (c := EuclideanSpace.basisFun (Fin d) ℝ k))
    exact h'.mono hsub
  · exact hc.1.mono fun n hn => hn.mono
      (hsub.trans ((Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall).trans hQW))
  · filter_upwards [hellW] with n hn t ht x hx z
    have he : ∑ i, ∑ j, epiCoeffMatrix ε (B n) t x i j * z i * z j =
        ε * ∑ i, ∑ j, (coordJet (B n t) (fun _ => 0) x).1⁻¹ i j * z i * z j := by
      simp only [epiCoeffMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn (t, x) (hsub ⟨ht, hx⟩) z) hε.le
  · intro k m
    obtain ⟨BA, hBA⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ (Finset.range (m + 1) ×ˢ (Finset.univ ×ˢ Finset.univ)))
      (Icc a b ×ˢ ball x₀ R)
      (fun (ι : ℕ × ℕ × Fin d × Fin d) n p => ‖iteratedFDeriv ℝ ι.2.1 (fun y =>
        iteratedDerivWithin ι.1 (fun s => epiCoeffMatrix ε (B n) s y ι.2.2.1 ι.2.2.2)
          (Icc a b) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hWo (hA ι.2.2.1 ι.2.2.2) hab hcyl
        ι.1 ι.2.1 hQc)
    obtain ⟨BS, hBS⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.univ))
      (Icc a b ×ˢ ball x₀ R)
      (fun (ι : ℕ × ℕ × Fin d) n p => ‖iteratedFDeriv ℝ ι.2.1 (fun y =>
        iteratedDerivWithin ι.1 (fun s => -ε * ∑ a, ∑ b,
          (coordJet (B n s) (fun _ => 0) y).1⁻¹ a b *
            jetChristoffel (coordJet (B n s) (fun _ => 0) y) ι.2.2 a b)
          (Icc a b) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hWo (hS ι.2.2) hab hcyl
        ι.1 ι.2.1 hQc)
    obtain ⟨Bc, hBc⟩ := exists_eventual_bound_finset
      (Finset.range (k + 1) ×ˢ Finset.range (m + 1)) (Icc a b ×ˢ ball x₀ R)
      (fun (ι : ℕ × ℕ) n p => ‖iteratedFDeriv ℝ ι.2 (fun y =>
        iteratedDerivWithin ι.1 (fun s => c n (s, y)) (Icc a b) p.1) p.2‖)
      (fun ι _ => eventual_mixed_bound_of_uniformlySmooth hWo hcW hab hcyl ι.1 ι.2 hQc)
    let BD := ∑ k : Fin d, ‖Lk k‖ * BS
    refine ⟨max (max BA BD) (max Bc 0), le_max_of_le_right (le_max_right _ _), ?_⟩
    filter_upwards [hBA, hBS, hBc, hSsm] with n hnA hnS hnc hnsm t ht x hx i hi j hj
    have hp : (t, x) ∈ Icc a b ×ˢ ball x₀ R := ⟨ht, hx⟩
    refine ⟨fun l q => ?_, ?_, ?_⟩
    · exact (hnA (i, j, l, q) (by simp [Finset.mem_product]; omega) (t, x) hp).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hsm : ∀ k' ∈ (Finset.univ : Finset (Fin d)), ContDiffOn ℝ ∞
          (Function.uncurry fun s y => Lk k' (-ε * ∑ a, ∑ b,
            (coordJet (B n s) (fun _ => 0) y).1⁻¹ a b *
              jetChristoffel (coordJet (B n s) (fun _ => 0) y) k' a b))
          (Icc a b ×ˢ ball x₀ R) := fun k' _ =>
        (Lk k').contDiff.comp_contDiffOn ((hnsm k').mono hsub)
      have hsum := RicciFlow.Analysis.Calculus.norm_mixed_jet_sum_le hJ isOpen_ball
        Finset.univ _ hsm ht hx i j
      refine (le_trans (le_of_eq rfl) hsum).trans ?_
      refine le_trans ?_ ((le_max_right BA BD).trans (le_max_left _ _))
      refine Finset.sum_le_sum fun k' _ => ?_
      rw [RicciFlow.Analysis.Calculus.mixed_jet_clm_comp (Lk k') hJ isOpen_ball
        ((hnsm k').mono hsub) i j ht hx]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left (hnS (i, j, k') (by simp [Finset.mem_product]; omega)
          (t, x) hp) (norm_nonneg _))
    · exact (hnc (i, j) (by simp [Finset.mem_product]; omega) (t, x) hp).trans
        ((le_max_left _ _).trans (le_max_right _ _))

/-! ## Assembly -/

/-- The case `ε > 0` over Moser's local maximum principle and the coefficient statement. -/
theorem euclideanParabolicInteriorPos_of_children {d : ℕ}
    (hMoser : EuclideanMoserBoundStatement d)
    (hCoeff : EuclideanCoefficientCylinderStatement d) :
    EuclideanParabolicInteriorPosStatement d := by
  intro B c w η ε p U hU hη hε hp hB hsymm hell hc hw heq hLp
  let u : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun n s y => w n (s, y)
  have hW : IsOpen (Ioo (-η) η ×ˢ U) := isOpen_Ioo.prod hU
  have hpde : ∀ (a b R : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)), a < b → -η < a → b < η →
      closedBall x₀ R ⊆ U → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
        cylinderOperator a b (EuclideanSpace.basisFun (Fin d) ℝ) (epiCoeffMatrix ε (B n))
          (epiCoeffDrift ε (B n)) (u n) t x = c n (t, x) * u n t x := by
    intro a b R x₀ hab ha hb hR
    have hQ : IsCompact (Icc a b ×ˢ closedBall x₀ R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hQW : Icc a b ×ˢ closedBall x₀ R ⊆ Ioo (-η) η ×ˢ U :=
      Set.prod_mono (Icc_subset_Ioo ha hb) hR
    filter_upwards [heq _ hQ hQW] with n hn t ht x hx
    exact cylinderOperator_eq_of_hasDerivAt hab (B n) (c n) (w n) ht x
      (hn (t, x) ⟨ht, ball_subset_closedBall hx⟩)
  have hherm : ∀ᶠ n in atTop, ∀ t x, (epiCoeffMatrix ε (B n) t x).IsHermitian :=
    hsymm.mono fun n h t x => epiCoeffMatrix_isHermitian ε (h t) x
  -- Step 1: a uniform `L^∞` bound on compacta, from Moser on small cylinders.
  have hLinf : ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U →
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ q ∈ Q, |w n q| ≤ M := by
    intro Q hQ hQW
    apply eventually_bound_of_local hQ (fun n q => |w n q|)
    intro q₀ hq₀
    obtain ⟨h, R, hh, hR, ha, hb, hball⟩ := exists_window_cylinder hU (hQW hq₀)
    have hR2 : closedBall q₀.2 R ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans hball
    have hA0 : 0 < max (-(q₀.1 - 2 * h)) (q₀.1 + h) := by
      rcases le_or_gt (q₀.1 + h) 0 with h0 | h0
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right h0
    obtain ⟨Cp, hCp⟩ := hLp (closedBall q₀.2 R) hR2 (isCompact_closedBall _ _)
      (max (-(q₀.1 - 2 * h)) (q₀.1 + h)) hA0 (max_lt (by linarith) hb)
    obtain ⟨ell, hell0, hAsm, hDsm, hcsm, hellip, hjet⟩ :=
      hCoeff B c η ε (q₀.1 - 2 * h) (q₀.1 + h) R U q₀.2 hU hε (by linarith) hR.le ha hb hR2 hB
      hsymm hell hc
    obtain ⟨K, -, hK⟩ := hjet 0 1
    obtain ⟨C, hC⟩ := hMoser (q₀.1 - 2 * h) (q₀.1 - h) (q₀.1 + h) R (R / 2) ell K p
      (max Cp 0) (by linarith) (by linarith) (by linarith) hell0 hp
    refine ⟨Ioo (q₀.1 - h) (q₀.1 + h) ×ˢ ball q₀.2 (R / 2),
      (isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨⟨by linarith, by linarith⟩, mem_ball_self (by linarith)⟩, C, ?_⟩
    filter_upwards [hw, hAsm, hDsm, hcsm, hherm, hellip, hK,
      hpde (q₀.1 - 2 * h) (q₀.1 + h) R q₀.2 (by linarith) ha hb hR2, hCp]
      with n hwn hAn hDn hcn hhn helln hKn hpden hCpn
    intro y hy
    have hy' := hC q₀.2 (ball q₀.2 (2 * R)) (epiCoeffMatrix ε (B n)) (epiCoeffDrift ε (B n))
      (fun t x => c n (t, x)) (u n) isOpen_ball (closedBall_subset_ball (by linarith))
      (hwn.mono (Set.prod_mono (Icc_subset_Ioo ha hb) (ball_subset_closedBall.trans hball)))
      hAn hDn hcn (fun t _ x _ => hhn t x) helln
      (fun t ht x hx j hj => by
        obtain ⟨h1, h2, h3⟩ := hKn t ht x hx 0 le_rfl j hj
        simp only [iteratedDerivWithin_zero] at h1 h2 h3
        exact ⟨h1, h2, h3⟩)
      hpden
      (fun t ht => (lintegral_mono_set ball_subset_closedBall).trans
        ((hCpn t ⟨by linarith [le_max_left (-(q₀.1 - 2 * h)) (q₀.1 + h), ht.1],
          by linarith [le_max_right (-(q₀.1 - 2 * h)) (q₀.1 + h), ht.2]⟩).trans
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
      y.1 ⟨hy.1.1.le, hy.1.2.le⟩ y.2 (ball_subset_closedBall hy.2)
    exact hy'
  -- Step 2: uniform bounds for every jet on compacta.
  refine ⟨hw, fun Q hQ hQW m => ?_⟩
  apply eventually_bound_of_local hQ (fun n q => ‖iteratedFDeriv ℝ m (w n) q‖)
  intro q₀ hq₀
  obtain ⟨h, R, hh, hR, ha, hb, hball⟩ := exists_window_cylinder hU (hQW hq₀)
  have hR2 : closedBall q₀.2 R ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨M, hM⟩ := hLinf (Icc (q₀.1 - 2 * h) (q₀.1 + h) ×ˢ closedBall q₀.2 R)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) (Set.prod_mono (Icc_subset_Ioo ha hb) hR2)
  obtain ⟨ell, hell0, hAsm, hDsm, hcsm, hellip, hjet⟩ :=
    hCoeff B c η ε (q₀.1 - 2 * h) (q₀.1 + h) R U q₀.2 hU hε (by linarith) hR.le ha hb hR2 hB
      hsymm hell hc
  have hmix : ∀ k j : ℕ, ∃ Cm : ℝ≥0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (q₀.1 - h) (q₀.1 + h), ∀ x ∈ closedBall q₀.2 (R / 2),
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun s => u n s y)
          (Icc (q₀.1 - h) (q₀.1 + h)) t) x‖ ≤ Cm := by
    intro k j
    obtain ⟨K, hK0, hK⟩ := hjet k (j + 2 * k)
    exact exists_eventual_inner_mixed_jet_bound (a := q₀.1 - 2 * h) (a₁ := q₀.1 - h)
      (b := q₀.1 + h) (R := R) (r := R / 2) (M := max M 0)
      (by linarith) (by linarith) (by linarith) hell0 hK0 (le_max_right M 0) q₀.2
      isOpen_ball (closedBall_subset_ball (by linarith)) (EuclideanSpace.basisFun (Fin d) ℝ)
      (fun n => epiCoeffMatrix ε (B n)) (fun n => epiCoeffDrift ε (B n))
      (fun n t x => c n (t, x)) u k j
      (hw.mono fun n hn =>
        hn.mono (Set.prod_mono (Icc_subset_Ioo ha hb) (ball_subset_closedBall.trans hball)))
      hAsm hDsm hcsm (hherm.mono fun n hn t _ x _ => hn t x) hellip
      (hK.mono fun n hn t ht x hx i hi j hj l q => (hn t ht x hx i hi j hj).1 l q)
      (hK.mono fun n hn t ht x hx i hi j hj => (hn t ht x hx i hi j hj).2.1)
      (hK.mono fun n hn t ht x hx i hi j hj => (hn t ht x hx i hi j hj).2.2)
      (hpde (q₀.1 - 2 * h) (q₀.1 + h) R q₀.2 (by linarith) ha hb hR2)
      (hM.mono fun n hn t ht x hx => (hn (t, x) ⟨ht, hx⟩).trans (le_max_left M 0))
  choose Cm hCm using hmix
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      ∀ t ∈ Icc (q₀.1 - h) (q₀.1 + h), ∀ x ∈ closedBall q₀.2 (R / 2),
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun s => u n s y)
          (Icc (q₀.1 - h) (q₀.1 + h)) t) x‖ ≤ Cm k j :=
    (eventually_all_finset _).2 fun k _ => (eventually_all_finset _).2 fun j _ => hCm k j
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hall.and hw)
  have hJ : UniqueDiffOn ℝ (Icc (q₀.1 - h) (q₀.1 + h)) := uniqueDiffOn_Icc (by linarith)
  have hJW : Icc (q₀.1 - h) (q₀.1 + h) ⊆ Ioo (-η) η := Icc_subset_Ioo (by linarith) hb
  have hBU : ball q₀.2 (R / 2) ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball)
  obtain ⟨Bd, -, hBd⟩ := exists_full_jet_bound_of_mixed_le
    (S := Icc (q₀.1 - h) (q₀.1 + h) ×ˢ ball q₀.2 (R / 2)) hJ
    (fun t ht => by
      rw [interior_Icc, closure_Ioo (by linarith : q₀.1 - h ≠ q₀.1 + h)]
      exact ht)
    isOpen_ball subset_rfl (fun i : {n : ℕ // N ≤ n} => u i.1)
    (fun i => (hN i.1 i.2).2.mono (Set.prod_mono (hJW) hBU)) m
    (fun k j hkj => ⟨Cm k j, (Cm k j).coe_nonneg, fun i q hq =>
      (hN i.1 i.2).1 k (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega))
        q.1 hq.1 q.2 (ball_subset_closedBall hq.2)⟩)
  refine ⟨Ioo (q₀.1 - h) (q₀.1 + h) ×ˢ ball q₀.2 (R / 2),
    (isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, mem_ball_self (by linarith)⟩, Bd, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  have hyS : y ∈ Icc (q₀.1 - h) (q₀.1 + h) ×ˢ ball q₀.2 (R / 2) :=
    ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
  have hb' := hBd ⟨n, hn⟩ y hyS
  have hfun : Function.uncurry (u n) = w n := rfl
  rw [hfun, iteratedFDerivWithin_eq_iteratedFDeriv (hJ.prod isOpen_ball.uniqueDiffOn)
    (((hN n hn).2.contDiffAt (hW.mem_nhds ⟨hJW hyS.1, hBU hy.2⟩)).of_le
      (by exact_mod_cast le_top)) hyS] at hb'
  exact hb'

/-- Time reversal reduces `ε < 0` to `ε > 0`. -/
theorem euclideanParabolicInterior_of_pos {d : ℕ}
    (hpos : EuclideanParabolicInteriorPosStatement d) :
    EuclideanParabolicInteriorStatement d := by
  intro B c w η ε p U hU hη hε hp hB hsymm hell hc hw heq hLp
  rcases lt_or_gt_of_ne hε with hneg | hposε
  · let L := timeFlip (EuclideanSpace ℝ (Fin d))
    have key := hpos (fun i σ => B i (-σ)) (fun i q => -c i (L q)) (fun i q => w i (L q))
      η (-ε) p U hU hη (neg_pos.2 hneg) hp hB.comp_timeFlip
      (hsymm.mono fun i h σ z v v' => h (-σ) z v v') ?_ hc.comp_timeFlip.neg ?_ ?_ ?_
    · simpa only [L, timeFlip_apply, neg_neg, Prod.mk.eta] using key.comp_timeFlip
    · intro Q hQ hQW
      obtain ⟨lam, hlam, hev⟩ := hell (L '' Q) (hQ.image L.continuous)
        (timeFlip_image_subset hQW)
      refine ⟨lam, hlam, ?_⟩
      filter_upwards [hev] with i hi q hq v
      exact hi (L q) ⟨q, hq, rfl⟩ v
    · filter_upwards [hw] with i hi
      exact hi.comp L.contDiff.contDiffOn fun q hq => timeFlip_mem.2 hq
    · intro Q hQ hQW
      filter_upwards [heq (L '' Q) (hQ.image L.continuous) (timeFlip_image_subset hQW)]
        with i hi q hq
      have h2 : HasDerivAt (fun τ => w i (L (τ, q.2))) _ q.1 :=
        (hi (L q) ⟨q, hq, rfl⟩).comp q.1 (hasDerivAt_neg q.1)
      simp only [L, timeFlip_apply] at h2 ⊢
      convert h2 using 1
      ring
    · intro K hK hKc a ha haη
      obtain ⟨C, hC⟩ := hLp K hK hKc a ha haη
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i hi σ hσ
      exact hi (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  · exact hpos B c w η ε p U hU hη hposε hp hB hsymm hell hc hw heq hLp

/-- **The Euclidean parabolic interior estimate**, over Moser's local maximum principle. -/
theorem euclideanParabolicInterior_of_children {d : ℕ}
    (hMoser : EuclideanMoserBoundStatement d) :
    EuclideanParabolicInteriorStatement d :=
  euclideanParabolicInterior_of_pos (euclideanParabolicInteriorPos_of_children hMoser
    (euclideanCoefficientCylinder_of_inverseMetric euclideanInverseMetric))

end RicciFlow.Analysis.Heat.ParabolicInterior
