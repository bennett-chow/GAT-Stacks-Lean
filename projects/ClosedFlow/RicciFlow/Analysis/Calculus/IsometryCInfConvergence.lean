/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.CInfConvergenceOfBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Isometries between `C^∞`-convergent coordinate metrics

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4; the same bootstrap
is used in Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31;
journal Theorem 9.21(a)) to compare two local diffeomorphisms into the same row.

A coordinate metric on an open set of `ℝⁿ` is written as a function `(z, v, w) ↦ a(z, v, w)`
that is bilinear in `(v, w)`, as in `rowSliceMetricCoord`. Consider smooth isometries `f_k` from
coordinate metrics `b_k` to coordinate metrics `a_k` (`f_k^* a_k = b_k`), both families tending
in `C^∞` on compacta to one smooth positive definite coordinate metric `m`, with `f_k → id`
locally uniformly.

* `IsometryDerivBoundsStatement` (posited; its docstring says why it is true): every derivative
  of `f_k` is eventually bounded on every compact set (the isometry bootstrap);
* `IsometryCInfConvergenceStatement`: `f_k → id` in `C^∞` on compacta;
  `isometryCInfConvergence_of_bounds` proves it from the bounds by Arzelà–Ascoli
  (`mapCInfConvergenceOnCompacts_of_bounds`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- **Derivative bounds for isometries between `C^∞`-convergent coordinate metrics** (a named
statement, posited). Let `U ⊆ V` be open in `ℝⁿ`; let `a_k` (on `V`), `b_k` (on `U`) and `m`
(on `V`) be coordinate metrics, bilinear in the two vector slots, with `m` smooth and positive
definite on `V`; let `a_k → m` and `b_k → m` in `C^∞` on `K × B₁ × B₁` for compacta `K` of `V`,
resp. `U`, with `a_k`, `b_k` eventually smooth near compacta. If on every compact `K ⊆ U`, for
large `k`, `f_k` is smooth at the points of `K` with
`b_k(z, v, w) = a_k(f_k z, Df_k(z) v, Df_k(z) w)`, and `f_k → id` uniformly on compacta of `U`,
then for every compact `K ⊆ U` and order `r` the `r`-th derivatives of `f_k` are eventually
uniformly bounded on `K`.

*Why true* (Hamilton 1995, §4, the isometry bootstrap). Fix a compact `K ⊆ U` and a compact
neighbourhood `K₁ ⊆ U` of it. For large `k`, `f_k` is smooth near `K₁`, satisfies the isometry
equation there, and maps `K₁` into a compact `K₂ ⊆ V` (`C⁰` convergence); this bounds `f_k`
itself. Write `A_k(y)`, `B_k(z)` for the bilinear forms; by bilinearity, `C^∞` convergence on
`K × B₁ × B₁` is `C^∞` convergence of the form-valued maps (evaluate on a basis of the unit
ball), and `A_k` is uniformly positive definite on `K₂` for large `k`, since `m` is (continuity
and compactness). The isometry equation `Df_kᵀ A_k(f_k) Df_k = B_k` bounds `Df_k` uniformly on
`K₁`. Differentiating it gives the Christoffel transformation law
`D²f_k(X, Y) = Df_k(Γ^{B_k}(X, Y)) - Γ^{A_k}(f_k)(Df_k X, Df_k Y)`, whose right side involves
only first derivatives of `f_k` and the Christoffel symbols (bounded in `C^∞` on compacta, as
`A_k⁻¹` and the derivatives of `A_k`, `B_k` are); differentiating it `r` times bounds
`D^{r+2} f_k` by derivatives of order `≤ r + 1` (chain and Leibniz rules), so by induction every
derivative of `f_k` is bounded on `K`. -/
def IsometryDerivBoundsStatement : Prop :=
  ∀ (n : ℕ) (U V : Set 𝔼[n]) (f : ℕ → 𝔼[n] → 𝔼[n]) (a b : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (m : 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ),
    IsOpen U → IsOpen V → U ⊆ V →
    ContDiffOn ℝ ∞ m (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v : 𝔼[n], v ≠ 0 → 0 < m (z, v, v)) →
    (∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, m (z, v, w) = B v w) →
    (∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, a k (z, v, w) = B v w) →
    (∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, b k (z, v, w) = B v w) →
    (∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p a m) →
    (∀ K ⊆ U, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p b m) →
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (z, v, w)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (z, v, w)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z ∧
      ∀ v w, b k (z, v, w) = a k (f k z, fderiv ℝ (f k) z v, fderiv ℝ (f k) z w)) →
    (∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f (fun z => z) atTop K) →
    ∀ K ⊆ U, IsCompact K → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (f k) z‖ ≤ C

/-- **Isometries between `C^∞`-convergent coordinate metrics converge in `C^∞`** (a named
statement): under the hypotheses of `IsometryDerivBoundsStatement`, `f_k → id` in `C^∞` on
compacta of `U`. Proved from `IsometryDerivBoundsStatement` by
`isometryCInfConvergence_of_bounds`. -/
def IsometryCInfConvergenceStatement : Prop :=
  ∀ (n : ℕ) (U V : Set 𝔼[n]) (f : ℕ → 𝔼[n] → 𝔼[n]) (a b : ℕ → 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ)
    (m : 𝔼[n] × 𝔼[n] × 𝔼[n] → ℝ),
    IsOpen U → IsOpen V → U ⊆ V →
    ContDiffOn ℝ ∞ m (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v : 𝔼[n], v ≠ 0 → 0 < m (z, v, v)) →
    (∀ z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, m (z, v, w) = B v w) →
    (∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, a k (z, v, w) = B v w) →
    (∀ k z, ∃ B : 𝔼[n] →L[ℝ] 𝔼[n] →L[ℝ] ℝ,
      ∀ v w, b k (z, v, w) = B v w) →
    (∀ K ⊆ V, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p a m) →
    (∀ K ⊆ U, IsCompact K → ∀ p : ℕ,
      MapCPConvergenceOn (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) p b m) →
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (z, v, w)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (z, v, w)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f k) z ∧
      ∀ v w, b k (z, v, w) = a k (f k z, fderiv ℝ (f k) z v, fderiv ℝ (f k) z w)) →
    (∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f (fun z => z) atTop K) →
    MapCInfConvergenceOnCompacts U f (fun z => z)

/-- **`C^∞` convergence of isometries from their derivative bounds**
(`IsometryCInfConvergenceStatement` over `IsometryDerivBoundsStatement`): the bounds, the
eventual smoothness and the pointwise convergence to the identity give `C^∞` convergence by
Arzelà–Ascoli (`mapCInfConvergenceOnCompacts_of_bounds`). -/
theorem isometryCInfConvergence_of_bounds (hb : IsometryDerivBoundsStatement) :
    IsometryCInfConvergenceStatement := by
  intro n U V f a b m hU hV hUV hm hpos hmB haB hbB ha hb' hasm hbsm hiso h0
  refine mapCInfConvergenceOnCompacts_of_bounds hU (fun K hKU hK => ?_)
    (hb n U V f a b m hU hV hUV hm hpos hmB haB hbB ha hb' hasm hbsm hiso h0)
    (fun z hz => ?_)
  · filter_upwards [hiso K hKU hK] with k hk z hz
    exact (hk z hz).1
  · exact (h0 {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at (mem_singleton z)

end RicciFlow.Analysis
