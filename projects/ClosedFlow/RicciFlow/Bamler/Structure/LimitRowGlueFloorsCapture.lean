/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsChildren

/-! # The capture child of the glued-map floors over a slice child and a time-shift child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueFloorsCapture_of_children` proves `LimitRowGlueFloorsCaptureStatement E`
(`LimitRowGlueFloorsChildren.lean`) over two children:

* `LimitRowGlueFloorsSliceCaptureStatement E` (capture at the time of the centre): the
  `g_k(T_k + t(x))`-ball of radius `r` about `ψ_k x` is the `ψ_k`-image of points of one compact
  `L' ⊆ ℛ*` at the time `t(x)`;
* `LimitRowGlueFloorsTimeShiftStatement E` (moving the centre in time): for `|σ| ≤ ρ²` there is
  `x_σ` in one compact `L'' ⊆ ℛ*` at time `t(x) + σ` such that the `g_k(T_k + t(x))`-ball of
  radius `ρ` about `ψ_k x` lies in the `g_k(T_k + t(x) + σ)`-ball of radius `r` about `ψ_k x_σ`.

*Assembly.* Apply the time-shift child to `K` (compact `L''`), the slice child to `L''` (compact
`L'`, radius `r`), and the time-shift child again with this `r` (radius `ρ`). For `x ∈ K`, `s`
with `|s - (T_k + t(x))| ≤ ρ²` and `y` in the `ρ`-ball about `ψ_k x`, put `σ = s - T_k - t(x)`:
`y` lies in the `r`-ball about `ψ_k x_σ` at time `s`, so the slice child at `x_σ ∈ L''` gives
`x' ∈ L'` with `t(x') = t(x_σ) = s - T_k` and `ψ_k x' = y`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **Child (capture at the time of the centre).** In the situation of the gluing core, for
the maps `ψ_k` of every core along every subsequence `κ` and every compact `K ⊆ ℛ*`, there are
a compact `L' ⊆ ℛ*` and `r > 0` such that, for large `k`, for `x ∈ K` every point `y` of the
`g_k(T_k + t(x))`-ball of radius `r` about `ψ_k x` is `ψ_k x'` with `x' ∈ L'` and
`t(x') = t(x)`.

*Why true* (the static argument of `LimitRow.windowRegularChart_ball_capture`, slice by slice).
Cover `K` by finitely many compact chart boxes `c(c'⁻¹ Q × [α, β]) ⊆ ℛ*` with thickenings
`c(c'⁻¹ Q' × [α, β]) ⊆ ℛ*`, `Q'` a compact neighbourhood of `Q`; let `L'` be the union of the
thickenings and `r` below a quarter of the Euclidean-comparable `g^∞`-distance from `Q` to
`∂Q'` on all boxes. Eventually `L' ⊆ U_k` (`exhausts`); there the slices of `ψ_k` are smooth
(`slice_smooth`), injective (`injOn`), with `ψ_k^* g_k(T_k + σ) ≥ g^∞_σ / 2` (`slice_metric` at
order `0`), hence injective local diffeomorphisms between manifolds of the same dimension
(`limitRowStarDim`), and a `g_k(T_k + σ)`-curve from `ψ_k x` of length `< r` cannot leave the
image of the slice of `int Q'` (`ball_subset_image_of_metric_lower_on_opens`). -/
def LimitRowGlueFloorsSliceCaptureStatement : Prop :=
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
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ L' : Set R.flow.SpaceTime, IsCompact L' ∧
          L' ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y : (Z (φ (κ k))).M,
          riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
            (G.map k x) y < ENNReal.ofReal r →
          ∃ x' ∈ L', (x'.time : ℝ) = x.time ∧ G.map k x' = y

variable (E) in
/-- **Child (moving the centre in time).** In the situation of the gluing core, for the maps
`ψ_k` of every core along every subsequence `κ` and every compact `K ⊆ ℛ*`, there is a compact
`L'' ⊆ ℛ*` such that for every `r > 0` there is `0 < ρ ≤ r` with: for large `k`, for `x ∈ K`
and `|σ| ≤ ρ²` there is `x_σ ∈ L''` with `t(x_σ) = t(x) + σ` and the `g_k(T_k + t(x))`-ball of
radius `ρ` about `ψ_k x` inside the `g_k(T_k + t(x) + σ)`-ball of radius `r` about `ψ_k x_σ`.

*Why true.* Cover `K` by finitely many compact chart boxes with time thickenings inside `ℛ*`
and let `L''` be the union of the thickened boxes; take `x_σ = c(p, t(x) + σ)` for
`x = c(p, t(x))`. By `time_vector` (and the non-degeneracy of `ψ_k^* g_k` from `slice_metric`)
the worldline speed `|∂_σ ψ_k(c(p, σ))|_{g_k}` tends to `0` uniformly on `L''`, so
`d_{g_k(T_k + t(x) + σ)}(ψ_k x_σ, ψ_k x) < r / 3` for `|σ| ≤ ρ²`. A
`g_k(T_k + t(x))`-curve from `ψ_k x` of length `< ρ ≤ r / 3` stays in the `ψ_k`-image of
`L''` (as in the slice child), where `|Rm_{g_k}| ≤ A` (`limitRowGlueFloorsCurvature`), so along
it `g_k(T_k + t(x) + σ) ≤ e^{2(n - 1) A ρ²} g_k(T_k + t(x)) ≤ 4 g_k(T_k + t(x))` for small `ρ`,
and its `g_k(T_k + t(x) + σ)`-length is `< 2ρ ≤ 2r / 3`. -/
def LimitRowGlueFloorsTimeShiftStatement : Prop :=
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
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ L'' : Set R.flow.SpaceTime, IsCompact L'' ∧
          L'' ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
        ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ σ : ℝ,
          |σ| ≤ ρ ^ 2 → ∃ xσ ∈ L'', (xσ.time : ℝ) = x.time + σ ∧ ∀ y : (Z (φ (κ k))).M,
            riemannianEDistOf (I := 𝓘(ℝ, E))
              ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
              (G.map k x) y < ENNReal.ofReal ρ →
            riemannianEDistOf (I := 𝓘(ℝ, E))
              ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (xσ.time : ℝ)))
              (G.map k xσ) y < ENNReal.ofReal r

/-! ## The assembly -/

/-- **The capture child over the slice and time-shift children** (see the module
docstring). -/
theorem limitRowGlueFloorsCapture_of_children
    (hslice : LimitRowGlueFloorsSliceCaptureStatement.{u} E)
    (hshift : LimitRowGlueFloorsTimeShiftStatement.{u} E) :
    LimitRowGlueFloorsCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L'', hL'', hL''s, hρ⟩ :=
    hshift Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L', hL', hL's, r, hr, hcap⟩ :=
    hslice Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G L'' hL'' hL''s
  obtain ⟨ρ, hρ0, -, hmove⟩ := hρ r hr
  refine ⟨L', hL', hL's, ρ, hρ0, ?_⟩
  filter_upwards [hmove, hcap] with k hk hkc
  intro x hx s hs y hy
  obtain ⟨xσ, hxσ, htσ, hball⟩ := hk x hx (s - (Z (φ (κ k))).T - (x.time : ℝ))
    (by rwa [show s - (Z (φ (κ k))).T - (x.time : ℝ) = s - ((Z (φ (κ k))).T + (x.time : ℝ))
      by ring])
  obtain ⟨x', hx', ht', hmap⟩ := hkc xσ hxσ y (hball y hy)
  refine ⟨x', hx', ?_, hmap⟩
  rw [ht', htσ]
  ring

end RicciFlow.Bamler.Structure
