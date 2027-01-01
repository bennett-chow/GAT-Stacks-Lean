/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorPaperSliceDensity

/-! # The anchor (3a) along the paper's route: a primed sibling and its adapter

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7183–7298, in particular Claim `Cl_x_pp_no_expansion` (lines 7240–7290) and lines 7292–7296.

**Why the frozen (3a) is not reached on the paper's route.** The frozen
`WeakBckwdsDevForwardSlabAnchorStatement` (`WeakBckwdsDevForwardSlabChildren.lean`) asks: points
`x'ᵢ` at bounded time-`Tᵢ` distance with `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10)`, and nothing else,
converge within `C` at a fixed time `s₀ ∈ (-1, 0)` to a regular point. The paper never proves a
statement of this form. In the paper the regularity of the limit of `(x'ᵢ, t*)` comes from where
`x'ᵢ` was chosen (lines 7262–7287): `d_{W₁}(ν_{xᵢ}, ν_{x'ᵢ}) ≥ A` and `yᵢ(x'ᵢ) = 0` place the
mass of the limit kernel `μ_{t*}` near a point `z'∞` whose ball `B(z'∞, A')` is Euclidean in the
splitting `ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋`; pseudolocality from `z'ᵢ` then *produces* the curvature
bound on `P(x'ᵢ, 0; 10)`. With only the curvature bound as hypothesis, the regularity of the limit
point is the "discarded worldline" question of Bamler II, Remark 6.21 / Theorem 9.58(b), which is
equivalent to the pole density floor `WeakBckwdsDevAnchorDensityFloorStatement`
(`WeakBckwdsDevAnchorPointLimit.lean`, child (P-ID), and its refute verdict). Also the paper's
anchor time is the slice time `t* ∈ [-2, -1]`, not a time in `(-1, 0)`.

**The primed sibling.** `WeakBckwdsDevForwardSlabAnchorStatement'` keeps the conclusion of (3a)
verbatim and adds exactly the context in which the consumer `weakBckwdsDevForwardSlab_pastCore`
calls (3a): the cone limit `L`, the subsequence `ξ`, and the paper's identification of `x'ᵢ` as
chart images `L.chart (ξ j) (z j)` of points `z j → x₀` in a sector (the Lean form of
"`(x'ᵢ, t*) → x''∞ ∈ ℛ_{t*}`", produced by child (2) `WeakBckwdsDevNoExpansionStatement`).
It is weaker than (3a) (`weakBckwdsDevForwardSlabAnchor'_of_anchor`), and the consumer closes
on it (`weakBckwdsDevForwardSlab_of_children'`, the adapter).

**The paper route for the primed anchor**, `weakBckwdsDevForwardSlabAnchor'_of_paper`:

* **(AP1) slice density, proved** (`weakBckwdsDevAnchorPaper_sliceDensity`): the chart
  identity and `potential_converges` give `K(pᵢ, Tᵢ; x'ᵢ, tᵢ) ≥ δ` at the slice (lines 7208–7209).
* **(AP2) slice limit, open** (`WeakBckwdsDevAnchorPaperSliceLimitStatement`): with that floor and
  the curvature bound, along a subsequence `(x'ᵢ, tᵢ)` converge within `C` to a regular point at
  the slice age `-L.age ∈ [-2, -1]` (Claim `Cl_x_pp_no_expansion`, lines 7240–7242).
* **(AP3) forward along the worldline, open** (`WeakBckwdsDevAnchorPaperForwardStatement`): from
  the slice anchor to a fixed `s₀ ∈ (-1, 0)` (lines 7292–7294: the flow of `∂_𝔱` on the static
  `ℛ` is an isometry, and the row metrics are almost static on `P(x'ᵢ, Tᵢ; 10)`).

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` input; neither `ℛ = ℛ*` nor `ℛ* ⊆ ℛ`. Nothing here is unconditional: the anchor rests on
the two open children (AP2) and (AP3).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The primed anchor -/

variable (E) in
/-- **The anchor (3a′), in the consumer's context** (Bamler III, lines 7240–7242 and
7292–7296). For rows satisfying (i)–(v), slices of age in `[1, 2]`, a cone limit `L`, points
`x'ᵢ` at bounded time-`Tᵢ` distance that are eventually chart images `L.chart (ξ j) (z j)` of
points `z j → x₀ ∈ L.sector θ₀`, with `|Rm| → 0` on `P(x'ᵢ, Tᵢ; 10)` along `ξ`, windows `D > 1`
along `L.subsequence ∘ ξ`, and every `𝔽`-limit `(φ, R, C)` of the limit rows along
`L.subsequence ∘ ξ`: along a further subsequence `κ` the points `x'` at a fixed time
`s₀ ∈ (-1, 0)` converge within `C` to `c(q, s₀)` for a regular chart `c`.

The conclusion is that of the frozen (3a) for the rows along `L.subsequence ∘ ξ`; the added
hypotheses are exactly the binders of `weakBckwdsDevForwardSlab_pastCore`.

*Refute verdict.* Not vacuous: static flat rows (flat tori of growing size) with `x'ᵢ` the
basepoints, `L` the flat slice limit and `R` the static flat limit satisfy every hypothesis and
the conclusion. Weaker than the frozen (3a) (`weakBckwdsDevForwardSlabAnchor'_of_anchor`), so not
false where (3a) is true. Times: `s₀ ∈ (-1, 0)` lies in every translated slab
(`shiftStart ≤ -D < -1`). Not circular: the regularity of the limit comes from the chart
identity with `L` (the paper's `x''∞ ∈ ℛ_{t*}`), not from a density floor at `s₀`; see (AP3) for
the residual risk. -/
def WeakBckwdsDevForwardSlabAnchorStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c : R.flow.RegularChart) (q : c.Carrier) (s₀ : ℝ)
      (hs₀ : s₀ ∈ c.times), s₀ ∈ Ioo (-1 : ℝ) 0 ∧
      CentredLimitPointsConverge C κ (fun _ => s₀)
        (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c.toSpaceTime (q, ⟨s₀, hs₀⟩))

/-- **The primed anchor is weaker than the frozen (3a)**: (3a) for the rows along
`L.subsequence ∘ ξ` is (3a′). -/
theorem weakBckwdsDevForwardSlabAnchor'_of_anchor
    (h3a : WeakBckwdsDevForwardSlabAnchorStatement.{u} E) :
    WeakBckwdsDevForwardSlabAnchorStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t _ L Rd x' hdist ξ hξ _ _ _ _ _ _ hcurv hD φ R C hlim
  exact h3a n hdim h2n Y _ _ _ _ _ _ (h.comp (L.strictMono.comp hξ).tendsto_atTop) hD Rd
    (fun j => x' (L.subsequence (ξ j)))
    ((L.strictMono.comp hξ).tendsto_atTop.eventually hdist) hcurv φ R C hlim

/-! ## The children of the primed anchor -/

variable (E) in
/-- **Child (AP2): the slice anchor** (Bamler III, Claim `Cl_x_pp_no_expansion`, lines
7240–7242: "the points `(x'ᵢ, t*)` converge to a point `x''∞ ∈ ℛ_{t*}` within `ℭ`"; Bamler II,
`Thm_compactness_sequence_pts`, Theorems 9.58 and 9.31). In the context of (3a′), if moreover
the pole kernel at the slice is eventually `≥ δ > 0` at `x'ᵢ`, then along a further subsequence
`κ` the points `x'ᵢ` at the relative slice times `tᵢ - Tᵢ` converge within `C` to `c(q, -L.age)`
for a regular chart `c` (`i = L.subsequence (ξ (φ (κ k)))`).

*Why true (route).* This is the proved pair `limitRowAlongCaptureSubconverge` /
`limitRowAlongCaptureScalar` at relative times in `[-2, -1]` instead of `[-1, 0)`: the radius
floor `r_Rm(x'ᵢ, tᵢ) ≥ 1` (the argument of `weakBckwdsDevAnchorRadiusFloor` with
`|s| ≤ 2`: `exp(2n²η) ≤ e² < 9`), the slice density floor, the Gaussian upper bound about an
`H_n`-centre (which needs the pointed Nash entropy at scale `≤ 2`; it is `≥ -Y - C(n)` because
`R ≥ -n/(2(tᵢ - kernelStart))` and the slab length tends to `∞`), point compactness, and
`Thm_conv_parab_nbhd` for regularity. The relative times converge to `-L.age`
(`age_converges`), so the limit time is `-L.age`. About 200–300 lines over the two producers,
once their time range is widened.

*Refute verdict.* Not vacuous (static flat rows). Times: `tᵢ - Tᵢ ∈ [-2, -1]` lies in the
translated slab once `D > 2`, and `κ` may skip finitely many indices, so the witnesses of
`CentredLimitPointsConverge` exist. The density floor is a hypothesis about the genuine kernel
at an interior slab time, not a junk value. Not circular: the floor is at the slice, where (AP1)
proves it from `L`; no floor at later times is assumed or implied. -/
def WeakBckwdsDevAnchorPaperSliceLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ,
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ δ : ℝ, 0 < δ → (∀ᶠ j in atTop,
    δ ≤ (X (L.subsequence (ξ j))).kernel (X (L.subsequence (ξ j))).data.basepoint
      (X (L.subsequence (ξ j))).time (x' (L.subsequence (ξ j))) (t (L.subsequence (ξ j)))) →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c : R.flow.RegularChart) (q : c.Carrier)
      (hs : -L.age ∈ c.times),
      CentredLimitPointsConverge C κ
        (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
        (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c.toSpaceTime (q, ⟨-L.age, hs⟩))

variable (E) in
/-- **Child (AP3): forward along the worldline** (Bamler III, lines 7292–7294: "for all `t < 0`
the map `U* → U*(t)` given by the flow of `∂_𝔱` on `ℛ` is a Riemannian isometry"; Bamler II
Theorem 9.31). In the context of (3a′), if along `κ` the points `x'ᵢ` at the relative slice
times converge within `C` to the regular point `c(q, -L.age)`, then along a further subsequence
they converge, at some fixed time `s₀ ∈ (-1, 0)`, to a regular point.

*Why true (route).* In the paper `ℛ = (M'∞ × ℝ^{n-2}) × ℝ₋` (line 7201,
`Thm_limit_from_almost_cone`): the `∂_𝔱`-worldline of `c(q, -L.age)` stays in `ℛ` for all
negative times. Its segment over `[-L.age, s₀]` is compact in `ℛ`, so the maps of Theorem 9.31
are eventually defined near it with `ψᵢ^* ∂_𝔱 → ∂_𝔱`; the row worldline of `x'ᵢ` stays in
`B_{Tᵢ}(x'ᵢ, 10)`, where `|Rm| → 0` on `[Tᵢ - 100, Tᵢ]` makes the row metrics almost static, so
`d_{Tᵢ+s₀}(x'ᵢ, ψᵢ(worldline at s₀)) → 0`, and Theorem 9.31(c) gives convergence within `C`.

*Refute verdict: open, residual risk.* Not vacuous (static flat rows). Times: `s₀ ∈ (-1, 0)` is
inside every translated slab. **Not weaker than a density floor:** with the proved upper pass
and positivity of `v^∞` on `ℛ` (`WeakBckwdsDevAnchorDensityFloor.lean`), (AP3) implies the pole
density floor at `s₀` for these chart-image points. Its route does not use that floor; it uses
the forward persistence of `∂_𝔱`-worldlines of regular points of `R`, which the paper takes from
the static splitting of `ℛ` and which is not yet formalized for the `𝔽`-limit `R` (the static
slice limit `L` lives at the slices only). The frozen (3b) uses the same worldline persistence
over `[-2, t₂]` in `ℛ*`, so one child "worldlines of `ℛ*` persist on `(-3, 0)`" would serve both
(AP3) and (3b). -/
def WeakBckwdsDevAnchorPaperForwardStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ,
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
    (hs : -L.age ∈ c.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c.toSpaceTime (q, ⟨-L.age, hs⟩)) →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ (c' : R.flow.RegularChart) (q' : c'.Carrier) (s₀ : ℝ)
      (hs₀ : s₀ ∈ c'.times), s₀ ∈ Ioo (-1 : ℝ) 0 ∧
      CentredLimitPointsConverge C κ' (fun _ => s₀)
        (fun k => x' (L.subsequence (ξ (φ (κ' k))))) (c'.toSpaceTime (q', ⟨s₀, hs₀⟩))

/-! ## The closure of the primed anchor -/

/-- **(3a′) over (AP2) and (AP3)**, with the proved slice density (AP1). -/
theorem weakBckwdsDevForwardSlabAnchor'_of_paper
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (hAP3 : WeakBckwdsDevAnchorPaperForwardStatement.{u} E) :
    WeakBckwdsDevForwardSlabAnchorStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ _ _ z _ hz hch hcurv hD φ R C hlim
  obtain ⟨δ, hδ, hden⟩ := weakBckwdsDevAnchorPaper_sliceDensity h ht L hξ hz hch
  obtain ⟨κ, hκ, c, q, hs, hconv⟩ :=
    hAP2 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ hcurv δ hδ hden hD φ R C hlim
  exact hAP3 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ hcurv hD φ R C hlim κ hκ c q hs
    hconv

/-! ## The adapter: the consumer closes on (3a′) -/

/-- **The past slab along a further subsequence**, over children 2, (3a′), 3b and Lane C's
proved 9a-2: `weakBckwdsDevForwardSlab_pastCore` with (3a′) in place of (3a). -/
theorem weakBckwdsDevForwardSlab_pastCore'
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (h3a' : WeakBckwdsDevForwardSlabAnchorStatement'.{u} E)
    (h3b : WeakBckwdsDevForwardSlabCaptureStatement.{u} E)
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n) {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitConeLimitGen n (n - 2) 1 X y t)
    {Rd : ℝ} {x' : ∀ i, (X i).data.M}
    (hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {θ₀ : L.Link} {x₀ : L.Limit} {z : ℕ → L.Limit}
    (hsec : x₀ ∈ L.sector θ₀) (hz : Tendsto z atTop (𝓝 x₀))
    (hch : ∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) (z j) = x' (L.subsequence (ξ j)))
    (hcurv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η)
    {V : Set L.Limit} (hVo : IsOpen V) (hVc : IsPreconnected V) (hx₀ : x₀ ∈ V)
    (hcl : IsCompact (closure V)) (hsub : closure V ⊆ L.sector θ₀)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, ∀ w ∈ closure V,
      ∀ s ∈ Icc (t (L.subsequence (ξ (φ k)))) ((X (L.subsequence (ξ (φ k)))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ k)))) s (L.chart (ξ (φ k)) w) ≤ η := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ, hφ, Rf, C, hlim⟩ :=
    limitRowSubseqSlabLimit Y (weakBckwdsDevSlabRows h L hξ hD) htol id strictMono_id
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-3)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := LimitRowSpacetimeMapsAlong''.nonempty_toPrime
    (limitRowSpacetimeWholeSequence' (E := E) Y (weakBckwdsDevSlabRows h L hξ hD) htol
      (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat fun σ hσ' => by
        obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (weakBckwdsDevSlabRows h L hξ hD) htol
          (id ∘ φ) Rf C hlim (-3) M hlt hS hI hIn hcompat σ hσ'
        exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
          hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩)
  -- the anchor (3a′)
  obtain ⟨κ, hκ, c₀, q₀, s₀, hs₀, hs₀m, hconv⟩ := h3a' n hdim h2n Y X D ε y U ψ h t ht L Rd x'
    hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv hD (id ∘ φ) Rf C hlim
  -- the capture (child 3b)
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hcov⟩ :=
    h3b n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc
      hx₀ hcl hsub hD (id ∘ φ) Rf C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ s₀ hs₀ hs₀m
      hconv t₂ ht₂
  -- flatness (child 2) and Lane C's 9a-2 on each piece
  have hsm : ∀ m, ∀ᶠ k in atTop, ∀ y' ∈ K m,
      Real.sqrt (normSq0S ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)))
        (Dg.map k y') 4
        ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).S.base.rm04
          ((weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) k)).T + (y'.time : ℝ)) (Dg.map k y')))
        ≤ η := fun m =>
    limitRowFlatImageCurvatureSmall Y (weakBckwdsDevSlabRows h L hξ hD) htol (id ∘ φ) Rf C hlim
      (-3) M hlt hS hI hIn hcompat Dg (c m) (a m) (b m) (hint m)
      (fun s hs q' => h2 n hdim h2n Y _ _ _ _ _ _ (h.comp (L.strictMono.comp hξ).tendsto_atTop)
        hD (id ∘ φ) Rf C hlim (c m) s (hint m hs) (by linarith [hs.2, hb0 m]) q')
      (K m) (hK m) (hKstar m) (hKchart m) η hη
  have hall := Filter.eventually_all.2 hsm
  refine ⟨fun k => (id ∘ φ) (κ k), (strictMono_id.comp hφ).comp hκ, ?_⟩
  filter_upwards [hcov, hκ.tendsto_atTop.eventually hall] with k hk hk2 w hw s hs'
  obtain ⟨m, y', hy'K, hy't, hy'map⟩ := hk w hw s hs'
  have hb := hk2 m y' hy'K
  have e : (weakBckwdsDevSlabRows h L hξ hD ((id ∘ φ) (κ k))).T + (y'.time : ℝ) = s := by
    rw [hy't]
    change (X (L.subsequence (ξ ((id ∘ φ) (κ k))))).time + _ = _
    ring
  rw [e] at hb
  change Real.sqrt (normSq0S ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.metric s)
    (Dg.map (κ k) y') 4
    ((X (L.subsequence (ξ ((id ∘ φ) (κ k))))).data.S.base.rm04 s (Dg.map (κ k) y'))) ≤ η at hb
  rw [hy'map] at hb
  exact hb

/-- **`WeakBckwdsDevForwardSlabStatement` (3A) over children 2, (3a′), 3b and 4**:
`weakBckwdsDevForwardSlab_of_children` with (3a′) in place of (3a). -/
theorem weakBckwdsDevForwardSlab_of_children'
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (h3a' : WeakBckwdsDevForwardSlabAnchorStatement'.{u} E)
    (h3b : WeakBckwdsDevForwardSlabCaptureStatement.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub
  have hpast : ∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' →
      IsCompact (closure V') → closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
    intro V' hV'o hV'c hx₀' hcl' hsub' t₂ ht₂ η hη
    have hdom : ∀ᶠ j in atTop, closure V' ⊆ L.domain (ξ j) :=
      hξ.tendsto_atTop.eventually (L.exhausts _ hcl')
    have hrm : ∀ᶠ j in atTop, ∀ w ∈ closure V',
        ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
          weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η := by
      refine eventually_of_forall_strictMono_subseq fun κ₀ hκ₀ => ?_
      have hσ0 : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
        (L.strictMono.comp (hξ.comp hκ₀)).tendsto_atTop
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp (hσ0.eventually (h.window_tendsto.eventually_gt_atTop 1))
      have hshift : StrictMono fun k => κ₀ (k + N₀) := fun a b hab => hκ₀ (by omega)
      have hshiftT : Tendsto (fun k => κ₀ (k + N₀)) atTop atTop := hshift.tendsto_atTop
      obtain ⟨φ, hφ, hev⟩ := weakBckwdsDevForwardSlab_pastCore' h2 h3a' h3b hdim h2n h ht L
        hdist (hξ.comp hshift) hsec (hz.comp hshiftT) (hshiftT.eventually hch)
        (fun η hη => hshiftT.eventually (hcurv η hη)) hV'o hV'c hx₀' hcl' hsub'
        (fun k => hN₀ (k + N₀) (by omega)) ht₂ hη
      exact ⟨fun k => φ k + N₀, fun a b hab => Nat.add_lt_add_right (hφ hab) N₀, hev⟩
    filter_upwards [hdom, hrm] with j hj1 hj2 w hw
    exact ⟨hj1 hw, hj2 w hw⟩
  intro η hη
  obtain ⟨τ, hτ, hfin⟩ := h4 n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec
    hz hch hcurv V hVo hVc hx₀ hcl hsub hpast η hη
  have hp := hpast V hVo hVc hx₀ hcl hsub (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ η hη
  filter_upwards [hp, hfin] with j hj1 hj2 w hw
  refine ⟨(hj1 w hw).1, fun s hs => ?_⟩
  by_cases hsτ : s ≤ (X (L.subsequence (ξ j))).time + -τ
  · exact (hj1 w hw).2 s ⟨hs.1, hsτ⟩
  · exact hj2 w hw s ⟨by linarith [not_le.mp hsτ], hs.2⟩

/-- **(3A) along the paper's route**: children 2, (AP2), (AP3), 3b and 4. -/
theorem weakBckwdsDevForwardSlab_of_paperChildren
    (h2 : WeakBckwdsDevFlatLimitChartsStatement.{u} E)
    (hAP2 : WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E)
    (hAP3 : WeakBckwdsDevAnchorPaperForwardStatement.{u} E)
    (h3b : WeakBckwdsDevForwardSlabCaptureStatement.{u} E)
    (h4 : WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E :=
  weakBckwdsDevForwardSlab_of_children' h2 (weakBckwdsDevForwardSlabAnchor'_of_paper hAP2 hAP3)
    h3b h4

end RicciFlow.Bamler.Structure
