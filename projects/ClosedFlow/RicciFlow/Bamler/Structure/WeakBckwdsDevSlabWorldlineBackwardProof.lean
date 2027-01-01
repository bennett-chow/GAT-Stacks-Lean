/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitWorldlineSurvivalProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSurvivalFloorExitPosQ
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof

/-! # (B) backward survival of slab-limit worldlines: the split (J594)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a), (g), l.4738–4760; the
Claim `eq_tdrrm_q_bound`, l.5803–5806, and the worldline sentence, l.5826–5828, of the proof of
`Thm_limit_from_almost_cone` at `k = n - 2`; `eq_q_infty_idenitities`, l.5753. Source note:
the project notes
`the project notes`, §2a, §2b, §3.

**Truth check of (B).** `WeakBckwdsDevSlabWorldlineBackwardStatement` is purely backward: it asks
survival on `(-132, 𝔱(x)]`. It is true; a posteriori it is part of `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`
(`Thm_limit_from_almost_cone`, case `k = n - Δ`). It asserts nothing about forward survival, and
only the backward half `(𝔱(x') - r̃², 𝔱(x')]` of `Lem_tdrrm` (g) is read below. The route in its
docstring has one gap: on the axis `q∞ = 0` the floor `r̃ ≥ c √q∞` is empty, and "points with
`q∞ = 0` are limits of points with `q∞ > 0`" gives no floor, since `Lem_tdrrm` (e) (`r̃` is
`1`-Lipschitz on slices) cannot be crossed with `c < 1` (source note §2b). The axis case is
therefore its own child (B-4), with the `W∞ = 0` route of the source note §3.

**The split.** `weakBckwdsDevSlabWorldlineBackward_of_children` proves (B) over:

* **(B-1)** `WeakBckwdsDevSlabBackwardRadiusStepStatement`: `Lem_tdrrm` (g), backward half, read
  at a point `x(σ)` of the worldline: a radius floor `ρ ≤ r̃(x(σ))` lets `x` survive on
  `(σ - ρ², σ]`.
* **(B-2)** `WeakBckwdsDevSlabBackwardSliceFloorStatement`: `r̃ ≥ c √q∞` in row form, a floor
  `ρ(q₀, G) > 0` of `r̃` on the radial band `q∞ ≥ q₀ > 0`, `f∞ ≤ G` at slices in `(-132, -1]`.
* **(B-3)** `WeakBckwdsDevSlabBackwardBandInvariantStatement`: `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`: the band
  passes backwards along the worldline.
* **(B-4)** `WeakBckwdsDevSlabBackwardAxisStatement`: the axis case (no band with `q₀ > 0`).

Glue (proved): off the axis, (B-3) puts every `x(σ)` in a band, (B-2) gives a uniform floor
`ρ`, and (B-1) extends the survival times backwards by `min ρ 1 ²` from each of them, so the
survival times cover `(-132, 𝔱(x)]`. The selected radius is the proved `Lem_tdrrm` (a) selection
`thm1560_exists_slabWindowRadius`.

No `Lem_tdrrm` (g) constant, `B1`, `B1-ii`, `NashRowOriginalRadius*`, `hstar`, `hessTensorAt`,
`SC`, `SC-a`, `FX`, `WC1`, `WC2`, `PW-*`, `K′`, `D`, `D-K`, `K1`, `K1-a`, `LemWeakBckwdsPseudo`
or `CurvBall` lemma, `Box216BridgeTransport`, `thm1560NoEarlyDeath_of_singularSliceNull`,
`hDevWA`, spine box or structure at `Δ ≥ 3` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(B-1) The backward half of `Lem_tdrrm` (g) at a point of the worldline** (Bamler III,
l.4752–4757). In the setting of `WeakBckwdsDevSlabWorldlineBackwardStatement`, let `r̃` be a
selected radius (`Thm1560IsSlabWindowRadius`, `Lem_tdrrm` (a)), `x` regular at a time
`𝔱(x) ∈ [-131, -1]`, `σ ∈ (-132, 𝔱(x)]` a survival time of `x`, and `0 < ρ ≤ 1` with
`ρ ≤ r̃(x(σ))`. Then `x` survives until every time of `(σ - ρ², σ]`.

*Why true.* `x(σ) ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`). By (a) the row radii `r_Rm(x'ᵢ, t'ᵢ)` at
approximants of `x(σ)` tend to `r̃(x(σ)) ≥ ρ`, so `|Rm| ≤ ρ'^{-2}` on the backward parabolic
balls `P(x'ᵢ, t'ᵢ; ρ')`, `ρ' < ρ`, and these converge smoothly (Bamler II Theorem 9.31,
`Cl_rrm_RRstar_conv`): `x(σ)` survives on `(σ - ρ², σ]` (the backward half of (g); no `T*` is
read). Composing with the worldline of `x` from `σ` to `𝔱(x)` gives the claim. Backward only:
`T*`-loss (l.915–917) concerns the forward end. Size: 150–250 (re-prove the backward half of
(g) from (a) and the local smooth convergence). -/
def WeakBckwdsDevSlabBackwardRadiusStepStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
    Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad →
  ∀ x : Rl.flow.regularPart, ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x,
    σ ∈ Ioc (-132 : ℝ) ((x : Rl.flow.SpaceTime).time : ℝ) →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ENNReal.ofReal ρ ≤ Rad ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val →
    Ioc (σ - ρ ^ 2) σ ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

variable (E) in
/-- **(B-2) `r̃ ≥ c √q∞` on a radial band** (Bamler III, Claim `eq_tdrrm_q_bound`, l.5803–5806,
from `Prop_extending_splitting_maps_almost_radial` and `Prop_eps_reg_codim_2`; `Lem_tdrrm` (a)).
For every selected radius `r̃`, `q₀ > 0` and `G` there is `ρ > 0` with `r̃(z) ≥ ρ` at every
regular `z` with `𝔱(z) ∈ (-132, -1]` in the radial band `(q₀, G)`
(`WeakBckwdsDevRadialBand`, the row form of `q∞(z) ≥ q₀`, `f∞(z) ≤ G`).

*Why true.* The argument of b1 (`WeakBckwdsDevSliceRadiusFloorPosQStatement`, source note §2a)
on the longer window: `fᵢ ≤ G` puts the approximants in `P*(xᵢ, Tᵢ; A(G, Y))` (`|σ| ≤ 132`);
`Prop_extending_splitting_maps_almost_radial` at pole scale `1` makes them strongly
`(n - 1, ε, βλ)`-split, `λ = min(√q₀/4, 1/2)`; `Aspt_working_ass` at `Δ = 2`
(`epsRegCodimTwoDomain`) gives `r_Rm ≥ εβλ`; (a) passes it to `r̃`. The windows
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` of the rows contain `(-132, -1]` eventually. Per point and per slice;
no worldline. In the flat model `r̃ = ∞`; on a static flat cone `r̃ ≈ c √q∞`. Size: 250–350. -/
def WeakBckwdsDevSlabBackwardSliceFloorStatement : Prop :=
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
  ∀ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
    Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad →
  ∀ q₀ G : ℝ, 0 < q₀ →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Rl.flow.SpaceTime, z ∈ Rl.flow.regularPart →
    (z.time : ℝ) ∈ Ioc (-132 : ℝ) (-1) →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) z q₀ G →
    ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **(B-3) The radial band passes backwards along `∂_𝔱`** (Bamler III,
`eq_q_infty_idenitities`, l.5753, `∂_𝔱 q∞ = 0`, and l.5828, `∂_𝔱 y∞ = 0`). For a regular `x`
with `𝔱(x) ∈ [-131, -1]` in the radial band `(q₀, G)`, `q₀ > 0`, there is `G'` such that every
point `x(σ)` of its backward worldline, at a survival time `σ ∈ (-132, 𝔱(x)]`, lies in the
radial band `(q₀/2, G')`.

*Why true.* The backward mirror of b2 (`WeakBckwdsDevRadialBandInvariantStatement`): on `ℛ`,
`∂_𝔱 q∞ = -4(f∞ - W∞) + 4τ|∇f∞|² = 0` and `∂_𝔱 y∞ = Δy∞ = 0` pointwise (no completeness), so
`q∞(x(σ)) = q∞(x)`, `|y∞(x(σ))| = |y∞(x)|` and
`f∞(x(σ)) - W∞ = |𝔱(x)| (f∞(x) - W∞) / |σ| ≤ f∞(x) - W∞` (`|σ| ≥ |𝔱(x)|`, `f∞ ≥ W∞`). Row
values along families converging to `x(σ)` (Bamler II Theorem 9.31) then lie in the band
`(q₀/2, G + 1)` eventually. Backward the potential decreases, so `G'` needs no time cap.
Size: 200–300. -/
def WeakBckwdsDevSlabBackwardBandInvariantStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ x : Rl.flow.regularPart, ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
  ∀ q₀ G : ℝ, 0 < q₀ →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
  ∃ G' : ℝ, ∀ σ ∈ Ioc (-132 : ℝ) ((x : Rl.flow.SpaceTime).time : ℝ),
    σ ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
    WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
      ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val (q₀ / 2) G'

variable (E) in
/-- **(B-4) The axis case** (Bamler III, l.5826–5828 at a point with `q∞ = 0`; source note §2b,
§3). If a regular `x` with `𝔱(x) ∈ [-131, -1]` lies in no radial band with `q₀ > 0`, then `x`
survives until every time of `(-132, 𝔱(x)]`.

*Why true.* No band means `q∞(x) = 0` (on `ℛ` the row values `qᵢ → q∞`, `fᵢ → f∞` along every
converging family, Bamler II Theorem 9.31). A regular zero of `q∞` forces a link component of
length `2π`, hence `W∞ = 0` (`SplitConeLimitGen.linkVolume_le`, `W∞ ≤ 0`); then
`Prop_NN_variation_bound` and Bamler HK Theorem 10.2 give `r_Rm → ∞` uniformly on
`P*(xᵢ, Tᵢ; A)` over the window, so `r̃ = ∞` there and (B-1) gives survival back to `-132`
(source note §3, steps 1–5; not circular: no worldline, no `hDev`). A posteriori the axis lies
in `ℛ = ℝⁿ × ℝ₋`. The floor of (B-2) is empty here, which is why this case is separate.
Size: 350–500 (split first: `W∞ = 0`; HK `ε`-regularity on `P*`; survival). -/
def WeakBckwdsDevSlabBackwardAxisStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ x : Rl.flow.regularPart, ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    (∀ q₀ G : ℝ, 0 < q₀ →
      ¬ WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G) →
    Ioc (-132 : ℝ) ((x : Rl.flow.SpaceTime).time : ℝ) ⊆
      (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

/-! ## The backward induction -/

/-- **Uniform backward steps cover the interval.** If `S ∋ s₀` and every `σ ∈ S ∩ (a, s₀]` has
`(σ - δ, σ] ⊆ S` for a fixed `δ > 0`, then `(a, s₀] ⊆ S`. -/
theorem weakBckwdsDev_Ioc_subset_of_backward_step {S : Set ℝ} {a s₀ δ : ℝ} (h0 : s₀ ∈ S)
    (hδ : 0 < δ) (hstep : ∀ σ ∈ S, σ ∈ Ioc a s₀ → Ioc (σ - δ) σ ⊆ S) : Ioc a s₀ ⊆ S := by
  intro s hs
  by_contra hsS
  have hne : (S ∩ Icc s s₀).Nonempty := ⟨s₀, h0, hs.2, le_rfl⟩
  have hbdd : BddBelow (S ∩ Icc s s₀) := ⟨s, fun σ hσ => hσ.2.1⟩
  have hsT : s ≤ sInf (S ∩ Icc s s₀) := le_csInf hne fun σ hσ => hσ.2.1
  obtain ⟨σ, hσ, hσT⟩ := exists_lt_of_csInf_lt hne
    (show sInf (S ∩ Icc s s₀) < sInf (S ∩ Icc s s₀) + δ by linarith)
  have hTσ : sInf (S ∩ Icc s s₀) ≤ σ := csInf_le hbdd hσ
  have hsσ : s < σ := lt_of_le_of_ne hσ.2.1 fun he => hsS (he ▸ hσ.1)
  have hsub := hstep σ hσ.1 ⟨by linarith [hs.1], hσ.2.2⟩
  by_cases hle : s ≤ σ - δ
  · have hτ : (σ - δ + sInf (S ∩ Icc s s₀)) / 2 ∈ S ∩ Icc s s₀ :=
      ⟨hsub ⟨by linarith, by linarith⟩, by linarith, by linarith [hσ.2.2]⟩
    have := csInf_le hbdd hτ
    linarith
  · exact hsS (hsub ⟨by linarith, hsσ.le⟩)

/-! ## The glue -/

/-- **(B) over (B-1)–(B-4).** On the axis, (B-4). Off the axis `x` lies in a band `(q₀, G)`,
`q₀ > 0`; (B-3) puts every `x(σ)`, `σ ∈ (-132, 𝔱(x)]`, in the band `(q₀/2, G')`; (B-2) gives a
floor `ρ` of the selected radius there; (B-1) extends the survival times by `(min ρ 1)²`
backwards from each `σ`; the backward induction covers `(-132, 𝔱(x)]`. -/
theorem weakBckwdsDevSlabWorldlineBackward_of_children
    (hB1 : WeakBckwdsDevSlabBackwardRadiusStepStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabBackwardSliceFloorStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabBackwardBandInvariantStatement.{u} E)
    (hB4 : WeakBckwdsDevSlabBackwardAxisStatement.{u} E) :
    WeakBckwdsDevSlabWorldlineBackwardStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx
  by_cases hband : ∃ q₀ G : ℝ, 0 < q₀ ∧
      WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j))) x.val q₀ G
  swap
  · exact hB4 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx
      fun q₀ G hq₀ hb => hband ⟨q₀, G, hq₀, hb⟩
  obtain ⟨q₀, G, hq₀, hb⟩ := hband
  obtain ⟨G', hG'⟩ :=
    hB3 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx q₀ G hq₀ hb
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
  obtain ⟨ρ, hρ, hfloor⟩ :=
    hB2 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ Rad hRad (q₀ / 2) G'
      (half_pos hq₀)
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  have h0 : ((x : Rl.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h1 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h1
  refine weakBckwdsDev_Ioc_subset_of_backward_step h0
    (pow_pos (lt_min hρ one_pos) 2) fun σ hσS hσ => ?_
  have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  refine hB1 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat κ Rad hRad
    x hx σ hσS hσ (min ρ 1) (lt_min hρ one_pos) (min_le_right _ _) ?_
  refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
    (hfloor _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ hσ hσS))
  rw [htime]
  exact ⟨hσ.1, hσ.2.trans hx.2⟩

end RicciFlow.Bamler.Structure
