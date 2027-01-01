/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsPrime
import RicciFlow.Bamler.Structure.CodimTwoConeSameChartsCoreRadial

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # Children of the primed same-chart statements, stated on the glued maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5915–5935); Bamler II, Theorem 9.31 (`Thm_smooth_convergence`) and
`Thm_limit_from_strong_splitting`, `Thm_limit_from_almost_cone` of Paper III.

The primed coordinate, radial and metric children of `CodimTwoConeSameChartsPrime.lean` are
closed in `CodimTwoConeSameChartsPrimeProof.lean` and `CodimTwoConeSameChartsPrimeMetric.lean`
over the following children. None mentions the cone
charts `G₀`; they speak of the glued maps `D` of Theorem 9.31 read through one regular chart
`c` of the limit and one chart `c'` of its carrier, on an open set `V` of chart coordinates whose
`∂_t`-orbits over `[-2, -1]` lie in `ℛ*`.

* `LimitRowSpacetimeSliceTransportStatement E` (**time transport**, geometric): for one row
  function `F_k` per index, if `F_k ∘ Ψ_k(t₂, ·) → L` in `C^∞` on compacta of `V`, then
  `F_k ∘ Ψ_k(t₁, ·) → L` as well. *Why true.* Write `Ψ̃_k(t, v) = (Ψ_k(t, v), T_k + t)`. By
  `D.joint_metric` and `D.time_vector` the coefficients `g_k(∂_t Ψ_k, dΨ_k ·)` tend to `0` and
  `g_k(dΨ_k ·, dΨ_k ·)` tend to the (invertible) limit metric in `C^∞` on space-time compacta of
  the chart region, so `∂_t Ψ_k = dΨ_k(X_k)` with `X_k → 0` in `C^∞`. The curves of a fixed
  point of `M_k` are the integral curves of `∂_t - X_k`, so `Ψ_k(t₁, ·) = Ψ_k(t₂, ·) ∘ τ_k`
  where `τ_k` is the flow of `∂_t - X_k` from `t₁` to `t₂`; `τ_k → id` in `C^∞` on compacta
  of `V` (smooth dependence of flows on the vector field), and eventually `τ_k(K) ⊆ V`. Hence
  `F_k ∘ Ψ_k(t₁, ·) = (F_k ∘ Ψ_k(t₂, ·)) ∘ τ_k → L`. No subsequence is needed.
* `CodimTwoConeSliceCoordLimitStatementGen E n` (**coordinates**, `Thm_limit_from_strong_
  splitting` in space-time): along a further subsequence the coordinates `yⁱ(T + t)` read
  through `Ψ_k(t, ·)` converge on `V`, at every `t ∈ (-2, -1)`, to **one** limit `L`.
  *Why true.* After a further subsequence `yⁱ ∘ Ψ̃_k → y∞` locally smoothly in space-time on
  `ℛ*` (the slice statement `LimitFromStrongSplittingStatement` at every time, with the
  space-time derivative bounds of the heat equation `□ yⁱ = 0`), and `∂_t y∞ = Δ y∞ = 0`
  since `∇² y∞ = 0` (`eq_y_infty_identities`); the regular chart's time direction is `∂_t`, so
  `y∞(c(c'⁻¹ v, t))` does not depend on `t`.
* `CodimTwoConeSliceRadialLimitStatementGen E n` (**radial functions**, `Thm_limit_from_almost_
  cone`): the same for `qᵢ(T + t) = 4(-t)(fᵢ - Wᵢ) - Σ (yʲᵢ)²`. *Why true.* After a further
  subsequence `fᵢ ∘ Ψ̃_k → f∞`, `yⁱ ∘ Ψ̃_k → y∞`, `Wᵢ → W∞`; the limit is static and
  self-similar, so `4τ(f∞ - W∞) - |y∞|² = q∞` with `q∞` invariant under `∂_t` (on the cone
  part `q∞ = s²` at every age, line 5917 and `eq_q_infty_idenitities`).
* `LimitRowSpacetimeSliceMetricTransportStatement E` (**metric transport**, geometric with the
  chain rule through a fixed smooth patch map) and `CodimTwoConeSliceMetricStaticStatementGen E n`
  (**static limit metric** on orbit regions) serve the primed metric child
  (`CodimTwoConeSameChartsPrimeMetric.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (time transport along the glued maps; Paper II, Theorem 9.31).** See the module
docstring. For glued maps `D` along `κ`, a regular chart `c`, a chart `c'` of its carrier, an
open `V ⊆ c'.target` whose orbits over the times between `t₁` and `t₂` (interior chart times)
lie in `ℛ*`, and eventually smooth row functions `F_k`: if `F_k ∘ Ψ_k(t₂, ·) → L` in `C^∞` on
compacta of `V`, then `F_k ∘ Ψ_k(t₁, ·) → L`. -/
def LimitRowSpacetimeSliceTransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ),
    StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ,
    ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
    ∀ (t₁ t₂ : ℝ) (h₁ : t₁ ∈ c.times) (h₂ : t₂ ∈ c.times), uIcc t₁ t₂ ⊆ interior c.times →
    (∀ v ∈ V, ∀ t ∈ uIcc t₁ t₂, ∀ h : t ∈ c.times,
      c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat) →
    ∀ F : ∀ k, (Z (φ (κ k))).M → ℝ, (∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F k)) →
    ∀ L : EuclideanSpace ℝ (Fin c.dim) → ℝ, ContDiffOn ℝ ∞ L V →
    MapCInfConvergenceOnCompacts V (fun k v => F k (lrstSliceRead (D.map k) c c' t₂ h₂ v)) L →
    MapCInfConvergenceOnCompacts V (fun k v => F k (lrstSliceRead (D.map k) c c' t₁ h₁ v)) L

variable (E) in
/-- The shared shape of the two slice-limit children: under the hypotheses of the frozen
same-chart children, for glued maps `D` along `κ` on a window `Ioo w 0` (`w < -2`), a regular
chart `c` whose times contain `[-2, -1]` in their interior, a chart `c'` of its carrier and an
open `V ⊆ c'.target` whose `∂_t`-orbits over `[-2, -1]` lie in `ℛ*`, along a further
subsequence `κ ∘ μ` the row functions `Fn m (T_m + t)` read through `Ψ(t, ·)` converge on `V`
at every `t ∈ (-2, -1)` to one smooth limit `L`. -/
def CodimTwoConeSliceLimitShape (n : ℕ)
    (Fn : ∀ {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
      (∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) → ∀ m, ℝ → (X m).M → ℝ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible
          (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        Icc (-2 : ℝ) (-1) ⊆ interior c.times →
      ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
      (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
        c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ L : EuclideanSpace ℝ (Fin c.dim) → ℝ,
        ContDiffOn ℝ ∞ L V ∧ ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
          MapCInfConvergenceOnCompacts V
            (fun k v => Fn X y (φ (κ (μ k))) ((X (φ (κ (μ k)))).T + t)
              (lrstSliceRead (D.map (μ k)) c c' t h v)) L

variable (E) in
/-- **Child (coordinates on the orbit region; `Thm_limit_from_strong_splitting` in
space-time, Paper II Theorem 9.31).** See the module docstring. -/
def CodimTwoConeSliceCoordLimitStatementGen (n : ℕ) (j : Fin (codimTwoSplitDim n)) : Prop :=
  CodimTwoConeSliceLimitShape.{u} E n fun _ y m t => y m j t

variable (E) in
/-- **Child (radial functions on the orbit region; `Thm_limit_from_almost_cone`,
lines 5742–5776 and 5915–5935).** See the module docstring. -/
def CodimTwoConeSliceRadialLimitStatementGen (n : ℕ) : Prop :=
  CodimTwoConeSliceLimitShape.{u} E n fun X y m t => (X m).radial (y m) t

variable (E) in
/-- **Child (metric transport along the glued maps, through a smooth patch map; Paper II,
Theorem 9.31).** For glued maps `D` along `κ`, a regular chart `c`, a chart `c'` of its
carrier, an open `V ⊆ c'.target` whose orbits over the times between `t₁` and `t₂` (interior
chart times) lie in `ℛ*`, and a smooth `θ : U → V` on an open subset of the half-space model,
the pull-backs of the row metrics at time `T_k + t₂` by `Ψ_k(t₁, ·) ∘ θ` converge in `C^∞` on
compacta of `U × E × E` to the pull-back by `c'⁻¹ ∘ θ` of the chart metric at time `t₂`.

Why true: as in `LimitRowSpacetimeSliceTransportStatement`, `Ψ_k(t₁, ·) = Ψ_k(t₂, ·) ∘ τ_k`
with `τ_k → id` in `C^∞` on compacta of `V`; `D.slice_metric` at `t₂` gives
`Ψ_k(t₂, ·)^* g_k(T_k + t₂) → g'_{t₂}` in the chart `c'`, and pulling back by the fixed smooth
`θ` (chain rule, bilinearity for unbounded vectors) gives the claim. -/
def LimitRowSpacetimeSliceMetricTransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ),
    StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ,
    ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
    ∀ (t₁ t₂ : ℝ) (h₁ : t₁ ∈ c.times) (_h₂ : t₂ ∈ c.times), uIcc t₁ t₂ ⊆ interior c.times →
    (∀ v ∈ V, ∀ t ∈ uIcc t₁ t₂, ∀ h : t ∈ c.times,
      c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat) →
    ∀ (m : ℕ) (U : Set (ConeHalfModel m))
      (θ : ConeHalfModel m → EuclideanSpace ℝ (Fin c.dim)),
      IsOpen U → ContDiffOn ℝ ∞ θ U → MapsTo θ U V →
      MapCInfConvergenceOnCompacts (U ×ˢ (univ : Set (ConeHalfModel m × ConeHalfModel m)))
        (fun k => coneChartMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t₂))
          (fun z => lrstSliceRead (D.map k) c c' t₁ h₁ (θ z)))
        (fun q => (c.metric t₂).inner (c'.symm (θ q.1))
          (mfderiv 𝓘(ℝ, ConeHalfModel m) (𝓡 c.dim) (fun z => c'.symm (θ z)) q.1 q.2.1)
          (mfderiv 𝓘(ℝ, ConeHalfModel m) (𝓡 c.dim) (fun z => c'.symm (θ z)) q.1 q.2.2))

variable (E) in
/-- **Child (the limit metric is static on orbit regions; lines 5915–5935).** Under the
hypotheses of the slice-limit children, the chart metrics `g'_t` agree at the carrier points
over `V` for all `t, t' ∈ (-2, -1)`.

Why true: along `φ` the rows are almost static with `δ_i → 0`, so through `D.joint_metric`
the limit is Ricci flat on `ℛ*`; the chart's flow satisfies `∂_t g' = -2 Ric(g') = 0` on the
`∂_t`-orbits over `[-2, -1]` of the points over `V`, which lie in `ℛ*`. -/
def CodimTwoConeSliceMetricStaticStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ w : ℝ, w < -2 → ∀ M : ℕ, (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible
          (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ →
      ∀ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
        c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
        Icc (-2 : ℝ) (-1) ⊆ interior c.times →
      ∀ V : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen V → V ⊆ c'.target →
      (∀ v ∈ V, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ h : t ∈ c.times,
        c.toSpaceTime (c'.symm v, ⟨t, h⟩) ∈
          limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      ∀ v ∈ V, ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ t' ∈ Ioo (-2 : ℝ) (-1),
        (c.metric t).inner (c'.symm v) = (c.metric t').inner (c'.symm v)

end RicciFlow.Bamler.Structure
