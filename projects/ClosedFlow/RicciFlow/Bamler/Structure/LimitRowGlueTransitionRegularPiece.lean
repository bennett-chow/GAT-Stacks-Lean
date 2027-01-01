/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionMapsPiece

/-! # Regularity of the transitions of a local atlas: three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), (b) and Claim 9.21.1), gluing of the chartwise maps; Hamilton 1995, §4.

`LimitRowGlueTransitionRegular A α β τ` (`LimitRowGlueTransitionMapsPiece.lean`) has four parts,
named here:

* `LimitRowGlueTransitionJointSmooth`: on compacta of the chart region over `W_α ∩ W_β`, the
  space-time chart reads of `τ_k` are eventually `C^∞` (interior chart times);
* `LimitRowGlueTransitionJointCInf`: these reads tend to `(σ, z) ↦ z` in `C^∞` on compacta of
  that region (all derivatives, `σ`-derivatives included);
* `LimitRowGlueTransitionSliceSmooth`: on compacta of a slice (any chart time, ends included),
  the slice reads of `τ_k` are eventually `C^∞`;
* `LimitRowGlueTransitionSliceCInf`: the slice reads tend to the identity in `C^∞`.

`limitRowGlueTransitionRegular_of_children` (`LimitRowGlueTransitionRegular.lean`) proves
`LimitRowGlueTransitionRegularStatement E` over three children, separated by mechanism:

* `LimitRowGlueTransitionSmoothStatement` (**inverse function theorem**): a `C⁰` family has both
  smoothness parts;
* `LimitRowGlueTransitionSliceCInfStatement` (**isometry bootstrap on a slice**): a `C⁰` family
  with smooth slice reads has `C^∞`-convergent slice reads;
* `LimitRowGlueTransitionJointCInfStatement` (**parametrised isometry bootstrap and the time
  vector**): a `C⁰` family with smooth joint reads has `C^∞`-convergent joint reads.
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

/-- **Eventually smooth joint reads** (the first part of `LimitRowGlueTransitionRegular`): on a
compact set of chart coordinates over `W_α ∩ W_β` the reads `(σ, z) ↦ c'(c⁻¹(τ_k(c(c'⁻¹ z, σ))))`
are `C^∞` for large `k`. -/
def LimitRowGlueTransitionJointSmooth
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)), IsCompact Q →
      Q ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (lrgcRead (τ k) c c') q

/-- **`C^∞`-convergent joint reads** (the second part of `LimitRowGlueTransitionRegular`): the
joint reads tend to `(σ, z) ↦ z` in `C^∞` on compacta of the chart region over
`W_α ∩ W_β`. -/
def LimitRowGlueTransitionJointCInf
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α ∩ A.dom β))
      (fun k => lrgcRead (τ k) c c') Prod.snd

/-- **Eventually smooth slice reads** (the third part of `LimitRowGlueTransitionRegular`): at a
chart time `s`, on a compact set of chart coordinates whose chart points lie in `W_α ∩ W_β`,
the slice reads `w ↦ c'(c⁻¹(τ_k(c(c'⁻¹ w, s))))` are `C^∞` for large `k`. -/
def LimitRowGlueTransitionSliceSmooth
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ Q : Set (EuclideanSpace ℝ (Fin c.dim)), IsCompact Q → Q ⊆ c'.target →
      (∀ z ∈ Q, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β) →
      ∀ᶠ k in atTop, ∀ z ∈ Q, ContDiffAt ℝ ∞ (fun w => lrgcRead (τ k) c c' (s, w)) z

/-- **`C^∞`-convergent slice reads** (the fourth part of `LimitRowGlueTransitionRegular`): at a
chart time `s`, the slice reads tend to the identity in `C^∞` on compacta of the chart
coordinates whose chart points lie in `W_α ∩ W_β`. -/
def LimitRowGlueTransitionSliceCInf
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α β : A.ι) (τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      {z | z ∈ c'.target ∧ c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β}
      (fun k w => lrgcRead (τ k) c c' (s, w)) (fun w => w)

end Predicates

variable (E) in
/-- **Child (smoothness, inverse function theorem).** In the situation of the core, over every
local atlas along a subsequence `κ`, the chart reads of every `C⁰` family of transition maps
(`LimitRowGlueTransitionC0`) are eventually smooth, jointly at interior chart times and on every
slice.

*Why true* (Bamler II, Theorem 9.21(a); inverse function theorem). Fix a compact `K` of chart
points over `W_α ∩ W_β` (a compact `Q` of coordinates maps onto one, the chart being an open
embedding). `C⁰` gives a compact `K' ⊆ W_α` with `τ_k(K) ⊆ K'` and `ψ^α_k ∘ τ_k = ψ^β_k` on
`K` for large `k`; take a compact neighbourhood `K'' ⊆ W_α` of `K'` (space-time is locally
compact near `ℛ*`, through the charts). For large `k`: `ψ^α_k` is smooth near `K''` jointly
(`eventually_joint_smooth`) and on slices (`eventually_slice_smooth`), same-time injective on
`K''` (`eventually_injOn`), and its slice derivative is injective on `K''`, because the pulled
back metrics are uniformly close to the positive definite `g^∞` (`slice_metric`). The charts
through `ℛ*` have dimension `dim E` (`limitRowStarDim`; if `c.dim ≠ dim E` the chart misses
`ℛ*` and every region is empty), so the inverse function theorem (slice-wise, and for
`(σ, y) ↦ (σ, Ψ^α_k(σ, y))` at interior times) gives a smooth local inverse `L` of `ψ^α_k` about
`τ_k(x)`, `x ∈ K`. Near `x`, `L ∘ ψ^β_k` takes values near `τ_k(x)`, hence in `K''`, and agrees
with `ψ^α_k ∘ τ_k` after `ψ^α_k`; same-time injectivity on `K''` gives `τ_k = L ∘ ψ^β_k` near
`x`. Since `τ_k → id` locally uniformly (`tendsto`) and the chart image is open, `τ_k` stays in
the image of `c` and of `c'`, so the read of `τ_k` is the composite of smooth maps there. -/
def LimitRowGlueTransitionSmoothStatement : Prop :=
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
          LimitRowGlueTransitionC0 A α β τ →
          LimitRowGlueTransitionJointSmooth A α β τ ∧ LimitRowGlueTransitionSliceSmooth A α β τ

variable (E) in
/-- **Child (slice `C^∞` convergence, isometry bootstrap).** In the situation of the core, over
every local atlas along a subsequence `κ`, a `C⁰` family of transition maps whose slice reads
are eventually smooth has slice reads tending to the identity in `C^∞`.

*Why true* (Bamler II, Theorem 9.21(a); Hamilton 1995, §4). Fix a chart time `s` and a compact
`Q` of coordinates over `W_α ∩ W_β`. For large `k` the slice read `f_k` of `τ_k` is smooth near
`Q` (hypothesis), takes values in a fixed compact set of coordinates over `W_α` (`C⁰`, the
chart being an open embedding) and satisfies `ψ^α_k ∘ f_k = ψ^β_k` near `Q`, so by the chain rule
`f_k^* G^α_k = G^β_k`, where `G^γ_k` is the coordinate expression of `(ψ^γ_k)^* g_k(T_k + s)`
(`rowSliceMetricCoord`). Both tend to the coordinate expression of `g^∞_s` in `C^∞` on compacta
(`slice_metric`), and `f_k → id` uniformly (`tendsto`). The isometry equation
`(df_k)ᵀ G^α_k(f_k) df_k = G^β_k` bounds `df_k` uniformly; the Christoffel transformation law
`∂²f_k = Γ^β_k · ∂f_k - Γ^α_k(f_k)(∂f_k, ∂f_k)` bounds `∂^{r+2} f_k` in terms of derivatives of
order `≤ r + 1` of `f_k` and the `C^∞`-bounded Christoffel symbols. Arzelà–Ascoli then gives
`C^∞` subsequential limits, which equal the `C⁰` limit `id`; so the whole sequence converges to
`id` in `C^∞`. -/
def LimitRowGlueTransitionSliceCInfStatement : Prop :=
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
          LimitRowGlueTransitionC0 A α β τ → LimitRowGlueTransitionSliceSmooth A α β τ →
          LimitRowGlueTransitionSliceCInf A α β τ

variable (E) in
/-- **Child (joint `C^∞` convergence, parametrised bootstrap and time vector).** In the
situation of the core, over every local atlas along a subsequence `κ`, a `C⁰` family of
transition maps whose joint reads are eventually smooth has joint reads tending to
`(σ, z) ↦ z` in `C^∞`.

*Why true* (Bamler II, Theorem 9.21(a), (b); Hamilton 1995, §4). On a compact `Q` of interior
coordinates over `W_α ∩ W_β`, the joint read `F_k(σ, z)` of `τ_k` is smooth for large `k`
(hypothesis) and `Ψ^α_k(σ, F_k(σ, z)) = Ψ^β_k(σ, z)` nearby. The slice argument of
`LimitRowGlueTransitionSliceCInfStatement`, run with the jointly `C^∞`-convergent metrics
(`joint_metric`), bounds every derivative in `z` uniformly in `σ`, with `σ`-derivatives of the
metrics entering the Christoffel law as parameters, so the `z`-derivatives of `F_k - snd`
tend to `0` uniformly on `Q`. Differentiating the identity in `σ` and pairing with
`dΨ^α_k(v) = dΨ^β_k((dF_k)⁻¹ v)` gives
`G^α_k(∂_σ F_k, v) = T^β_k((dF_k)⁻¹ v) - T^α_k(F_k)(v)`, where `T^γ_k` are the mixed coefficients
(`lrstTimeCoord`), which tend to `0` in `C^∞` (`time_vector`); with `G^α_k → g^∞` this gives
`∂_σ F_k → 0` in `C^∞`, and induction on the number of `σ`-derivatives gives every mixed
derivative. -/
def LimitRowGlueTransitionJointCInfStatement : Prop :=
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
          LimitRowGlueTransitionC0 A α β τ → LimitRowGlueTransitionJointSmooth A α β τ →
          LimitRowGlueTransitionJointCInf A α β τ

end RicciFlow.Bamler.Structure
