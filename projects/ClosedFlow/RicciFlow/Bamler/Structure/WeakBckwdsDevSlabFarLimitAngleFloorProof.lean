/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitRegularBallPrimeProof

/-! # (F-ang) the polar-chart angle floor fixed from `L`: the split (job J600)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199; `Thm_limit_from_almost_cone` (Thm 15.80), lines 5742–5770, at `k = n - 2`.

J589's (F-ang) `WeakBckwdsDevSlabFarLimitAngleFloorStatement` is closed here over three
children. The floor is read from the unit level set
`N_L = {x ∈ L.Limit | q∞(x) = 1, y∞(x) = 0}` (`q∞ = 4τ∞(f∞ - W∞) - |y∞|²`, source (15.81)),
not from the field `L.Link` (see J589's module docstring for why `L.Link` is not enough).

* (A-1) `WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement`: the set `unitLinkLengths L` of lengths
  of the components of `N_L` is finite.
* (A-2) `WeakBckwdsDevSlabPolarChartTransferStatement`: a flat cone polar chart of period `θ > 0`
  in a regular chart of any slab limit at a time `s ∈ [-131, -1]` gives one of the same period in
  `L.Limit` (the isometric embedding `ℛ_s(Rl) ≅ ℛ_{-τ∞}(Rl) → L.Limit`).
* (A-3) `WeakBckwdsDevSlabLimitPolarPeriodStatement`: a flat cone polar chart of period `θ > 0` in
  `L.Limit` has `θ` a component length of `N_L` or `θ = 2π`.

The glue `weakBckwdsDevSlabFarLimitAngleFloor_of_children` takes `2 α₀ = min (S ∪ {2π})` for the
finite set `S = unitLinkLengths L` of positive reals.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used; no `hessTensorAt`, no `NashRow*` input; no
slice-level chain (S-a)/(S-a2..4)/hb1/hb2.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary on the static limit slice -/

namespace SplitStaticLimitGen

variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- **The unit level set** `N_L = {q∞ = 1, y∞ = 0}` of the static limit slice
(`Thm_limit_from_almost_cone`, line 5766: on `{q∞ > 0}` the function `q∞` is the square of
the cone radius, so `N_L` is the link at radius one). -/
def unitLevelSet (L : SplitStaticLimitGen n k X y t) : Set L.Limit :=
  {x | L.radialPotential x = 1 ∧ ∀ a, L.coordinate a x = 0}

/-- **The component lengths of `N_L`**: `ℓ > 0` such that some smooth unit-speed `ℓ`-periodic
loop, injective on `[0, ℓ)`, parametrises a whole connected component of `N_L`. -/
def unitLinkLengths (L : SplitStaticLimitGen n k X y t) : Set ℝ :=
  {ℓ | 0 < ℓ ∧ ∃ γ : ℝ → L.Limit, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧
    (∀ u, γ (u + ℓ) = γ u) ∧ InjOn γ (Ico 0 ℓ) ∧
    (∀ u, L.metric.inner (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u (1 : ℝ)) = 1) ∧
    range γ = connectedComponentIn L.unitLevelSet (γ 0)}

/-- **A flat cone polar chart of `C(S¹_θ) × ℝʲ` in the static limit slice**: `ConePolarChartOn`
with the chart metric `c.metric s` replaced by `L.metric`. -/
def IsLimitPolarChart (L : SplitStaticLimitGen n k X y t) {j : ℕ}
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin j) → L.Limit) (θ : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) ∞ Φ {p | 0 < p.1} ∧
    (∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), Φ (p.1, p.2.1 + θ, p.2.2) = Φ p) ∧
    InjOn Φ {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} ∧
    ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), 0 < p.1 →
      ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin j),
        L.metric.inner (Φ p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) Φ p v)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) Φ p v) =
          v.1 ^ 2 + p.1 ^ 2 * v.2.1 ^ 2 + ‖v.2.2‖ ^ 2

end SplitStaticLimitGen

/-! ## (A-1) finitely many component lengths of `N_L` -/

variable (E) in
/-- **(A-1) Bamler III obligation: `N_L` has finitely many component lengths**
(`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`, the compact link of l.5768).
Hypotheses of (B3-b) on the rows and a row-maximal cone limit `L`.

*Why true.* Fix one slab limit `Rl` (any `ξ`, `κ₀`; one exists by `𝔽`-compactness). Thm 15.80
at `k = n - Δ = n - 2` gives `ℛ(Rl) = (M' × ℝⁿ⁻²) × ℝ₋` with `{q∞ > 0} ⊆ M'` the cone over a
*compact* 1-dimensional link `N'` (l.5768), so `N'` is finitely many circles. The `f∞`- and
`y∞`-preserving isometric open embedding `ℛ_{-τ∞}(Rl) → L.Limit` of (A-2) has dense image
(Gaussian mass `1` on both sides: `IsRowMaximal` and l.5766), and flowing along `∇√q∞`, `∇y∞`
every component of `N_L` meets the image, so `N_L` is the image of `{1} × N'`. A circle of
length `ℓ` has `ℓ` as its only unit-speed injective period, so `unitLinkLengths L` has at most
as many elements as `N'` has components. Size: 150–250 (split: the embedding of (A-2) with
dense image; the level-set identification; finiteness from compactness of `N'`).

*Refute note.* Flat tori of growing size: `L.Limit = ℝⁿ`, `N_L` one circle, lengths `{2π}`. -/
def WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
    L.toSplitStaticLimitGen.unitLinkLengths.Finite

/-! ## (A-2) transfer of polar charts from the slab limit to `L.Limit` -/

variable (E) in
/-- **(A-2) Bamler III obligation: polar charts of a slab limit transfer to `L.Limit`**
(`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`; `Lem_weak_bckwds_pseudo`,
lines 7186–7199). Hypotheses of (B3-b). A flat cone polar chart `Φ` of period `θ > 0` in a
regular chart `c` of an `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows at `s ∈ [-131, -1]` gives a
flat cone polar chart of `L.Limit` with the same period.

*Why true.* By the engine, `c.dim = n` (`Φ` makes `c` nonempty). Thm 15.80 at `k = n - 2`
makes `ℛ(Rl)` a constant flow, so worldlines give an isometry `ℛ_s(Rl) ≅ ℛ_{-τ∞}(Rl)` with
`τ∞ = L.age`. Points of `ℛ_{-τ∞}(Rl)` are limits of row points at `t (L.subsequence (ξ (κ₀ i)))`
with a curvature-radius floor and bounded potential; `IsRowMaximal` captures them in a compact
set of `L.Limit`, and smooth convergence on both sides (`metric_converges`, the engine) makes
the induced map `ι : ℛ_{-τ∞}(Rl) → L.Limit` a well defined, injective, smooth local isometry.
Then `ι ∘ (worldline) ∘ c.slice s ∘ Φ` satisfies `IsLimitPolarChart` with period `θ`.
Size: 200–300 (split: static worldline isometry; the capture map `ι`; composition). -/
def WeakBckwdsDevSlabPolarChartTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ s : ℝ, s ∈ Icc (-131 : ℝ) (-1) →
  ∀ (c : Rl.flow.RegularChart), s ∈ c.times →
  ∀ (θ : ℝ) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → c.Carrier),
    0 < θ → ConePolarChartOn c Φ θ s →
    ∃ Φ' : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → L.Limit,
      L.toSplitStaticLimitGen.IsLimitPolarChart Φ' θ

/-! ## (A-3) the period of a polar chart of `L.Limit` -/

variable (E) in
/-- **(A-3) Bamler III obligation: the period of a polar chart of `L.Limit` is a component
length of `N_L` or `2π`** (`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`).
Hypotheses of (B3-b) and a row-maximal cone limit `L`.

*Why true.* Through (A-2) with dense image, each component `V` of `L.Limit` is
`C(S¹_ℓ)° × ℝⁿ⁻²` with `q∞ = r²`, `y∞` the `ℝⁿ⁻²` coordinate, and `V ∩ N_L` the circle
`{r = 1, y = 0}` of length `ℓ`; or `V = ℝⁿ` (vertex axis regular, `ℓ = 2π`). `Φ` lands in
one `V` (connected domain). Lift `Φ` to the universal cover `Ũ = {(r, φ, y) | r > 0}` of both
sides and develop into `ℝⁿ`: `dev ∘ Φ̃ = A ∘ dev` with `A ∈ E(n)`. As `dev` maps onto `ℝⁿ`
minus the axis on both sides, `A` fixes the axis, so `Φ̃(r, φ, y) = (r, ±φ + φ₀, B y + b)`.
Descending, `θ ∈ ℓ ℤ`, and injectivity on `[0, θ)` forces `θ = ℓ` (in `ℝⁿ`: `θ = 2π`). The
unit-speed loop `u ↦ (1, u, 0)` of `V` gives `ℓ ∈ unitLinkLengths L`. Size: 200–300 (split:
component structure of `L.Limit`; the developing-map argument in a flat cone). -/
def WeakBckwdsDevSlabLimitPolarPeriodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ (θ : ℝ) (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) → L.Limit),
    0 < θ → L.toSplitStaticLimitGen.IsLimitPolarChart Φ θ →
    θ ∈ L.toSplitStaticLimitGen.unitLinkLengths ∨ θ = 2 * Real.pi

/-! ## The glue -/

/-- A finite set of positive reals together with `2π` has a positive lower bound. -/
theorem exists_pos_le_of_finite_pos {S : Set ℝ} (hS : S.Finite) (hpos : ∀ ℓ ∈ S, 0 < ℓ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 2 * Real.pi ∧ ∀ ℓ ∈ S, a ≤ ℓ := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (insert (2 * Real.pi) S) id
    (hS.insert _) (Set.insert_nonempty _ _)
  refine ⟨a, ?_, hmin _ (Set.mem_insert _ _), fun ℓ hℓ => hmin ℓ (Set.mem_insert_of_mem _ hℓ)⟩
  rcases ha with rfl | ha
  · positivity
  · exact hpos a ha

/-- **(F-ang) over (A-1), (A-2) and (A-3).** (A-1) makes `S = unitLinkLengths L` a finite set
of positive reals; take `2 α₀ = min (S ∪ {2π}) > 0`. A slab-limit polar chart of period
`θ > 0` transfers to `L.Limit` by (A-2), and (A-3) puts `θ` in `S ∪ {2π}`, so `2 α₀ ≤ θ`. -/
theorem weakBckwdsDevSlabFarLimitAngleFloor_of_children
    (hfin : WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement.{u} E)
    (htr : WeakBckwdsDevSlabPolarChartTransferStatement.{u} E)
    (hper : WeakBckwdsDevSlabLimitPolarPeriodStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitAngleFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨a, ha, ha2π, haS⟩ := exists_pos_le_of_finite_pos
    (hfin n hdim h2n Y X D ε y U ψ hrows t ht L hL) (fun ℓ hℓ => hℓ.1)
  refine ⟨a / 2, by positivity, fun ξ hξ hD κ₀ Rl Cr hlim s hs c hsc θ Φ hθ hΦ => ?_⟩
  obtain ⟨Φ', hΦ'⟩ := htr n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim s hs
    c hsc θ Φ hθ hΦ
  rcases hper n hdim h2n Y X D ε y U ψ hrows t ht L hL θ Φ' hθ hΦ' with hθS | hθ2π
  · linarith [haS θ hθS]
  · linarith

end RicciFlow.Bamler.Structure
