/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Parametrised isometries with a time vector: the named statement

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4; Bamler II,
arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), (b)), comparison of two space-time maps into the same row.

Coordinates are `(σ, z) ∈ ℝ × ℝⁿ`. A family of coordinate metrics is written
`(σ, z, v, w) ↦ a(σ, z, v, w)`, bilinear in `(v, w)` (as `lrstRowMetricCoord`), and a family of
mixed coefficients `(σ, z, v) ↦ t(σ, z, v)`, linear in `v` (as `lrstTimeCoord`).
`ParamIsometryCInfConvergenceStatement` says: if the maps `F_k(σ, ·)` are isometries from `b_k`
to `a_k`, the mixed coefficients satisfy the time law
`t^b_k(σ, z, v) = t^a_k(σ, F_k, d_z F_k v) + a_k(σ, F_k, ∂_σ F_k, d_z F_k v)`, the metrics tend
to one positive definite `m` and the mixed coefficients to `0` in `C^∞` on compacta, and
`F_k → (σ, z) ↦ z` locally uniformly, then `F_k → (σ, z) ↦ z` in `C^∞` on compacta, all mixed
derivatives included. The statement is posited here; its docstring says why it is true.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- **Parametrised isometries with a convergent time vector converge in `C^∞`** (a named
statement). Let `U ⊆ V` be open in `ℝ × ℝⁿ`; let `a_k`, `m` (over `V`) and `b_k` (over `U`) be
coordinate metrics `(σ, z, v, w) ↦ ·`, bilinear in `(v, w)`, with `m` smooth and positive
definite over `V`, and `t^a_k` (over `V`), `t^b_k` (over `U`) mixed coefficients `(σ, z, v) ↦ ·`,
linear in `v`. Suppose `a_k → m`, `b_k → m`, `t^a_k → 0` and `t^b_k → 0` in `C^∞` on compacta,
all of them eventually smooth near compacta. If on every compact `K ⊆ U`, for large `k`, `F_k`
is smooth at the points `q = (σ, z)` of `K` and
`b_k(σ, z, v, w) = a_k(σ, F_k q, d_z F_k v, d_z F_k w)` and
`t^b_k(σ, z, v) = t^a_k(σ, F_k q, d_z F_k v) + a_k(σ, F_k q, ∂_σ F_k, d_z F_k v)`, and
`F_k → (σ, z) ↦ z` uniformly on compacta of `U`, then `F_k → (σ, z) ↦ z` in `C^∞` on compacta
of `U`.

*Why true* (Hamilton 1995, §4, the isometry bootstrap with a parameter). Fix compacta
`K ⊆ K₁ ⊆ U`, `K` in the interior of `K₁`. For large `k`, `F_k` maps `K₁` into a compact subset
of `V` and `a_k` is uniformly positive definite there (`m` is, and `a_k → m` uniformly).
*Spatial derivatives.* On each slice `F_k(σ, ·)` is an isometry from `b_k(σ)` to `a_k(σ)`: the
isometry equation bounds `d_z F_k` uniformly on `K₁`, and the Christoffel transformation law
`d_z² F_k(X, Y) = d_z F_k(Γ^{b_k}(X, Y)) - Γ^{a_k}(F_k)(d_z F_k X, d_z F_k Y)` bounds
`d_z^{r+2} F_k` by spatial derivatives of order `≤ r + 1` of `F_k` and derivatives of the
metrics; all bounds are uniform in `σ` because the metric bounds are joint.
*Time derivatives.* For large `k`, `d_z F_k` is invertible and `a_k` positive definite, so the
time law determines `∂_σ F_k` as a fixed smooth expression in `t^b_k`, `t^a_k ∘ F_k`, `a_k ∘ F_k`,
`(d_z F_k)⁻¹`; differentiating it, every mixed derivative `∂_σ^j d_z^α F_k` with `j ≥ 1` is a
polynomial in lower-order derivatives of `F_k` and derivatives of `t^a_k, t^b_k, a_k` and
`(d_z F_k)⁻¹`, each term containing a derivative of `t^a_k` or `t^b_k`, which tend to `0`.
So all derivatives of `F_k` are bounded on `K`, the mixed ones with `j ≥ 1` tend to `0`, and by
Arzelà–Ascoli every subsequence has a further subsequence converging in `C^∞` on `K`, whose
limit is the `C⁰` limit `(σ, z) ↦ z`; hence the whole sequence converges in `C^∞`. -/
def ParamIsometryCInfConvergenceStatement : Prop :=
  ∀ (n : ℕ) (U V : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a b : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ)
    (m : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ)
    (ta tb : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U → IsOpen V → U ⊆ V →
    (∀ x : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (x.1, x.2.1) ∈ V → ContDiffAt ℝ ∞ m x) →
    (∀ q ∈ V, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < m (q.1, q.2, v, v)) →
    (∀ q : ℝ × EuclideanSpace ℝ (Fin n), ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ v w, m (q.1, q.2, v, w) = B v w) →
    (∀ k (q : ℝ × EuclideanSpace ℝ (Fin n)), ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ v w, a k (q.1, q.2, v, w) = B v w) →
    (∀ k (q : ℝ × EuclideanSpace ℝ (Fin n)), ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ v w, b k (q.1, q.2, v, w) = B v w) →
    (∀ k (q : ℝ × EuclideanSpace ℝ (Fin n)), ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ∀ v, ta k (q.1, q.2, v) = L v) →
    (∀ k (q : ℝ × EuclideanSpace ℝ (Fin n)), ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ∀ v, tb k (q.1, q.2, v) = L v) →
    MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ V} a m →
    MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ U} b m →
    MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ V} ta (fun _ => 0) →
    MapCInfConvergenceOnCompacts {x | (x.1, x.2.1) ∈ U} tb (fun _ => 0) →
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (a k) (q.1, q.2, v, w)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v w,
      ContDiffAt ℝ ∞ (b k) (q.1, q.2, v, w)) →
    (∀ K ⊆ V, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v,
      ContDiffAt ℝ ∞ (ta k) (q.1, q.2, v)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v,
      ContDiffAt ℝ ∞ (tb k) (q.1, q.2, v)) →
    (∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (F k) q ∧
      (∀ v w, b k (q.1, q.2, v, w) = a k (q.1, F k q,
        fderiv ℝ (fun z => F k (q.1, z)) q.2 v, fderiv ℝ (fun z => F k (q.1, z)) q.2 w)) ∧
      ∀ v, tb k (q.1, q.2, v) = ta k (q.1, F k q, fderiv ℝ (fun z => F k (q.1, z)) q.2 v) +
        a k (q.1, F k q, fderiv ℝ (fun σ => F k (σ, q.2)) q.1 1,
          fderiv ℝ (fun z => F k (q.1, z)) q.2 v)) →
    (∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F Prod.snd atTop K) →
    MapCInfConvergenceOnCompacts U F Prod.snd

end RicciFlow.Analysis
