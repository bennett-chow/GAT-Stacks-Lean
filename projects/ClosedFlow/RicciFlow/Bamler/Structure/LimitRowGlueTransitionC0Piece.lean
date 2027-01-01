/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionMapsPiece

/-! # The `C⁰` transitions of a local atlas: two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueTransitionC0_of_children` (`LimitRowGlueTransitionC0.lean`) proves
`LimitRowGlueTransitionC0Statement E` over two children, stated here:

* `LimitRowStarSliceBallStatement` (limit side): a compact `K` inside an open `U ⊆ ℛ*` lies in
  the interior of a compact `K' ⊆ U` containing every same-time point at slice distance `< ε`
  from `K`, for some `ε > 0`;
* `LimitRowGlueNearPreimageStatement` (atlas side): on a compact `K ⊆ W_α ∩ W_β`, for every
  `δ > 0` and large `k`, `ψ^β_k x` has a same-time `ψ^α_k`-preimage at slice distance `< δ`
  from `x`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (slice balls about compacta of `ℛ*`).** In the situation of the core, a compact `K`
inside an open `U ⊆ ℛ*` lies in the interior of a compact `K' ⊆ U`, and for some `ε > 0` every
same-time point at slice distance `< ε` from a point of `K` lies in `K'`.

*Why true* (Bamler II, Theorem 9.31). `ℛ*` is open in the natural topology, which on `ℛ*` is
the manifold topology of the regular part, a smooth space-time (Bamler II, §9.4), so `ℛ*` is
locally compact and `K` has a compact neighbourhood `K' ⊆ U`. In a regular chart about
`x₀ ∈ K` (a product `V × J` with `V` open in a manifold and metrics `g^∞_t`, `t ∈ J`, uniformly
equivalent), `d_t` restricted to a slice of `ℛ*` agrees near `x₀` with the `g^∞_t`-length
distance, so for a compact neighbourhood `Q × J'` of `x₀` inside the interior of `K'` the
`d_t`-balls of a fixed radius about points of `Q × J'` stay in `K'`; finitely many such charts
cover `K`. -/
def LimitRowStarSliceBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ K U : Set R.flow.SpaceTime, IsCompact K → IsOpen U → K ⊆ U →
        U ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K ⊆ interior K' ∧ K' ⊆ U ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ w : R.flow.Slice x.time, dist w x.point < ε →
            (⟨x.time, w⟩ : R.flow.SpaceTime) ∈ K'

variable (E) in
/-- **Child (near same-time preimages).** In the situation of the core, over every local atlas
along a subsequence `κ`, for members `α, β`, a compact `K ⊆ W_α ∩ W_β` and `δ > 0`, for large
`k` every `ψ^β_k x`, `x ∈ K`, is `ψ^α_k z` for a point `z` of the slice of `x` with
`d_t(z, x) < δ`.

*Why true* (Bamler II, Theorem 9.21(a), Claim 9.21.1). The charts through `ℛ*` have dimension
`dim E` (`limitRowStarDim`), and `(ψ^α_k)^* g_k(T_k + t) → g^∞_t` in `C^∞` on compacta of `W_α`,
uniformly in `t` on compacta (`slice_metric`, `joint_metric`). On a compact neighbourhood `K''`
of `K` in `W_α` the slices of `ψ^α_k` are therefore, for large `k`, local diffeomorphisms with
`(ψ^α_k)^* g_k ≥ g^∞ / 4`, injective (`eventually_injOn`); lifting `g_k`-paths (the image of the
interior of `K''` is open and its frontier is `g_k`-far from `ψ^α_k(K)`), the image of the
`g^∞_t`-ball of radius `2r` about `x ∈ K` contains the `g_k`-ball of radius `r` about
`ψ^α_k x`, for all `r` below a fixed `r₀`. By `close`, `d_{g_k}(ψ^α_k x, ψ^β_k x) < r` for large
`k`, so `ψ^β_k x = ψ^α_k z` with `z` in the `g^∞_t`-ball of radius `2r` about `x`, and
`d_t(z, x) ≤ 2r` since `d_t` is at most the `g^∞_t`-length distance on `ℛ*_t`. -/
def LimitRowGlueNearPreimageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ α β, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α ∩ A.dom β →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ K, ∃ w : R.flow.Slice x.time,
            dist w x.point < δ ∧ A.map α k ⟨x.time, w⟩ = A.map β k x

end RicciFlow.Bamler.Structure
