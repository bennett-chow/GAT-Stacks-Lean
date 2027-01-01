/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionPiece

/-! # Transition maps of a local atlas: the `C⁰` part and the regularity part

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21 and Claim 9.21.1), gluing of the chartwise maps; Hamilton 1995, §4.

The transition maps `τ^{αβ}_k = (ψ^α_k)⁻¹ ∘ ψ^β_k` of a local atlas
(`LimitRowGlueTransitionMaps`, `LimitRowGlueTransitionPiece.lean`) split into two parts:

* `LimitRowGlueTransitionC0 A α β τ`: `τ_k` preserves time, satisfies `ψ^α_k ∘ τ_k = ψ^β_k` on
  compacta of `W_α ∩ W_β` for large `k` with values in a fixed compact subset of `W_α`, and
  tends to the identity locally uniformly (the fields `map_time`, `map_eq`, `tendsto`);
* `LimitRowGlueTransitionRegular A α β τ`: the chart reads of `τ_k` are eventually smooth and
  tend to the identity in `C^∞`, jointly at interior chart times and on every slice (the fields
  `joint_smooth`, `joint`, `slice_smooth`, `slice`).

Two children state that a `C⁰` family exists (`LimitRowGlueTransitionC0Statement`) and that
every `C⁰` family is regular (`LimitRowGlueTransitionRegularStatement`); their docstrings say
why they are true. `limitRowGlueTransitionMaps_of_children` (`LimitRowGlueTransitionMaps.lean`)
assembles the transition maps from them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Predicates

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **The `C⁰` part of transition maps** `τ_k` of a local atlas between members `α`, `β`: the
fields `map_time`, `map_eq` and `tendsto` of `LimitRowGlueTransitionMaps`. -/
def LimitRowGlueTransitionC0 (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  (∀ k x, ((τ k x).time : ℝ) = x.time) ∧
  (∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α ∩ A.dom β →
    ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      τ k x ∈ K' ∧ A.map α k (τ k x) = A.map β k x) ∧
  (∀ x ∈ A.dom α ∩ A.dom β, ∀ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ N', τ k y ∈ N)

/-- **The regularity part of transition maps** `τ_k` of a local atlas between members `α`,
`β`: the fields `joint_smooth`, `joint`, `slice_smooth` and `slice` of
`LimitRowGlueTransitionMaps`. -/
def LimitRowGlueTransitionRegular (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  (∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact Q →
      Q ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (lrgcRead (τ k) c c') q) ∧
  (∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α ∩ A.dom β))
      (fun k => lrgcRead (τ k) c c') Prod.snd) ∧
  (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (EuclideanSpace ℝ (Fin c.dim)), IsCompact Q → Q ⊆ c'.target →
      (∀ z ∈ Q, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ z ∈ Q, ContDiffAt ℝ ∞ (fun w => lrgcRead (τ k) c c' (s, w)) z) ∧
  (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      {z | z ∈ c'.target ∧ c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β}
      (fun k w => lrgcRead (τ k) c c' (s, w)) (fun w => w))

end Predicates

variable (E) in
/-- **Child (`C⁰` transitions).** In the situation of the core, over every local atlas along a
subsequence `κ`, every pair `α, β` of members has a `C⁰` family of transition maps
(`LimitRowGlueTransitionC0`).

*Why true* (Bamler II, Theorem 9.21(a), Claim 9.21.1). The charts through `ℛ*` have dimension
`dim E` (`limitRowStarDim`) and `(ψ^α_k)^* g_k(T_k + t) → g^∞_t` in `C^∞` (`slice_metric`), so on
a compact neighbourhood `K''` of a compact `K' ⊆ W_α` the slices of `ψ^α_k` are, for large `k`,
local diffeomorphisms which are almost isometric, and injective (`eventually_injOn`). Lifting
`g_k`-paths through them (quantitative inverse function theorem), the image of the
`g^∞_t`-ball of radius `2r` about `y ∈ K'` contains the `g_k(T_k + t)`-ball of radius `r` about
`ψ^α_k(y)`. For a compact `K ⊆ W_α ∩ W_β` and `K'` a compact neighbourhood of `K`, `close`
puts `ψ^β_k(x)` in that ball about `ψ^α_k(x)` for `x ∈ K`, so `ψ^β_k(x)` has a same-time
preimage `z` under `ψ^α_k` with `d_t(z, x) → 0` uniformly on `K`. Choosing `τ_k(x)` as a
same-time preimage in `W_α` of almost minimal `d_t`-distance to `x` (and `τ_k(x) = x` when there
is none), injectivity on a fixed compact set of points `d_t`-near `K` identifies `τ_k(x)` with
that preimage for large `k`, which gives `map_eq` and `tendsto`. -/
def LimitRowGlueTransitionC0Statement : Prop :=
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
        ∀ α β, ∃ τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
          LimitRowGlueTransitionC0 A α β τ

variable (E) in
/-- **Child (regularity of transitions).** In the situation of the core, over every local atlas
along a subsequence `κ`, every `C⁰` family of transition maps (`LimitRowGlueTransitionC0`) is
regular (`LimitRowGlueTransitionRegular`).

*Why true* (Bamler II, Theorem 9.21(a), (b); Hamilton 1995, §4). Near a compact `K ⊆ W_α ∩ W_β`,
`τ_k` takes values in a fixed compact `K' ⊆ W_α` with `ψ^α_k ∘ τ_k = ψ^β_k`; on a compact
neighbourhood `K''` of `K'` the map `(σ, y) ↦ (σ, Ψ^α_k(σ, y))` is, for large `k`, a smooth
(`eventually_joint_smooth`) local diffeomorphism (slice derivative injective since the pulled
back metrics tend to `g^∞`, equal dimensions by `limitRowStarDim`) and injective
(`eventually_injOn`), so `τ_k` is its smooth inverse composed with `Ψ^β_k`; since `τ_k → id`
locally uniformly and chart images are open, the chart reads of `τ_k` are, near the given
compacta, these smooth local expressions. Slice by slice they are isometries between
`(ψ^β_k)^* g_k` and `(ψ^α_k)^* g_k`, both `C^∞`-convergent to `g^∞` (`slice_metric`,
`joint_metric`): the isometry equation bounds the first derivatives, the Christoffel
transformation law bounds every higher derivative in terms of lower ones, and Arzelà–Ascoli
with the `C⁰` limit `id` gives `C^∞` convergence to the identity. Differentiating
`Ψ^α_k ∘ τ_k = Ψ^β_k` in `σ` and pairing with `dΨ^α_k`, the mixed coefficients of both maps
(`time_vector`, tending to `0`) give `G^α_k(∂_σ τ_k, ·) → 0` in `C^∞`, hence `∂_σ τ_k → 0`. -/
def LimitRowGlueTransitionRegularStatement : Prop :=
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
        ∀ α β (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime),
          LimitRowGlueTransitionC0 A α β τ → LimitRowGlueTransitionRegular A α β τ

end RicciFlow.Bamler.Structure
