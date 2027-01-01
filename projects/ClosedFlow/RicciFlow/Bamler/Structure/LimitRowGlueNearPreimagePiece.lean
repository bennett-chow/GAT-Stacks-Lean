/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionC0Piece

/-! # Near same-time preimages: the local child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueNearPreimage_of_local` (`LimitRowGlueNearPreimage.lean`) proves
`LimitRowGlueNearPreimageStatement E` over the child stated here,
`LimitRowGlueNearPreimageLocalStatement E`: for compacta `K₁ ⊆ interior K₂ ⊆ K₂ ⊆ W_α` and
large `k`, at every time `t` the slice of `ψ^α_k` on `K₂` has local inverses that are
`2`-Lipschitz from the `g_k(T_k + t)`-distance to `d_t`, about every point of a compact set
containing `ψ^α_k((K₁)_t)`.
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
/-- **Child (local `2`-Lipschitz inverses of the slices).** In the situation of the core, over
every local atlas along a subsequence `κ`, for a member `α` and compacta
`K₁ ⊆ interior K₂`, `K₂ ⊆ W_α`, for large `k` and every time `t` there is a compact
`S ⊆ M_k` containing `ψ^α_k((K₁)_t)` such that every point of `S` has an open neighbourhood `N`
with: if `w₁, w₂ ∈ N` and `w₁ = ψ^α_k(t, z₁)` with `(t, z₁) ∈ K₂`, then `w₂ = ψ^α_k(t, z₂)` for
some `(t, z₂) ∈ K₂` with `d_t(z₁, z₂) ≤ 2 d_{g_k(T_k + t)}(w₁, w₂)`.

*Why true* (Bamler II, Theorem 9.21(a), Claim 9.21.1). The regular charts through `K₂ ⊆ ℛ*`
have dimension `dim E` (`limitRowStarDim`), and `(ψ^α_k)^* g_k(T_k + t) → g^∞_t` in `C⁰`
uniformly on `K₂` (`joint_metric`, on finitely many chart boxes covering `K₂`, whose times are
interior since `t(K₂) ⊆ (a, 0)`). So for large `k` the slices of `ψ^α_k` on `K₂` are smooth
(`eventually_slice_smooth`), injective (`eventually_injOn`) and satisfy
`(ψ^α_k)^* g_k ≥ g^∞ / 4`; by the inverse function theorem they are local diffeomorphisms at
the points of `(K₁)_t`, which are interior to `K₂`. Take `S = ψ^α_k((K₁)_t)` (compact: the
image of a compact set under a continuous map). About `w = ψ^α_k(t, z)`, `(t, z) ∈ K₁`, pick a
chart neighbourhood `V ⊆ (K₂)_t` of `z` on which `ψ^α_k` is a diffeomorphism onto an open set
containing a `g_k`-ball `B(w, ρ)`, and `N = B(w, ρ / 3)`. By injectivity and compactness of
`(K₂)_t`, a preimage `z₁ ∈ (K₂)_t` of `w₁ ∈ N` lies in `V` (shrinking `ρ`); a `g_k`-path from
`w₁` to `w₂` of length `< d(w₁, w₂) + η < ρ` stays in `B(w, ρ)`, lifts through `(ψ^α_k|_V)⁻¹`
to a `g^∞_t`-path of at most twice its length, and `d_t` is at most the `g^∞_t`-length distance
in a chart (`edist_slice_le_riemannianEDistOf`); let `η → 0`. -/
def LimitRowGlueNearPreimageLocalStatement : Prop :=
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
        ∀ α, ∀ K₁ K₂ : Set R.flow.SpaceTime, IsCompact K₁ → IsCompact K₂ →
          K₁ ⊆ interior K₂ → K₂ ⊆ A.dom α →
          ∀ᶠ k in atTop, ∀ t : R.times, ∃ S : Set (Z (φ (κ k))).M, IsCompact S ∧
            (∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ K₁ →
              A.map α k ⟨t, z⟩ ∈ S) ∧
            ∀ w ∈ S, ∃ N : Set (Z (φ (κ k))).M, IsOpen N ∧ w ∈ N ∧
              ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ z₁ : R.flow.Slice t,
                (⟨t, z₁⟩ : R.flow.SpaceTime) ∈ K₂ → A.map α k ⟨t, z₁⟩ = w₁ →
                ∃ z₂ : R.flow.Slice t, (⟨t, z₂⟩ : R.flow.SpaceTime) ∈ K₂ ∧
                  A.map α k ⟨t, z₂⟩ = w₂ ∧
                  edist z₁ z₂ ≤ 2 * riemannianEDistOf (I := 𝓘(ℝ, E))
                    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)) w₁ w₂

end RicciFlow.Bamler.Structure
