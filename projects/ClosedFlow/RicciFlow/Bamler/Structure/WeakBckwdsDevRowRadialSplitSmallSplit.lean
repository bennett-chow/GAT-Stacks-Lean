/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialRadiusFloorPrime
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Child (Sp′) of b1-i′ over the local radial mass along band families

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_extending_splitting_maps_almost_radial`
(l.4198) as used in the Claim `eq_tdrrm_q_bound` (l.5812–5829), the radial mass bound
`eq_intint_bigger_la2` (l.5816) for small `τ'`. Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
Theorem 9.31 (local smooth convergence on `ℛ`) is the regularity input of the open children.

`WeakBckwdsDevRowRadialSplitSmallStatement'` (frozen in
`WeakBckwdsDevRowRadialRadiusFloorPrime.lean`) is proved here over one child, the radial mass
along band families (`WeakBckwdsDevRowRadialMassAlongStatement'`). That child is proved over three
local children, in the pattern of `codimTwoTdrrmRatioRadialMass_of_children`:

* `WeakBckwdsDevRowRadialKernelConcentrationStatement'` (proved over a curvature-radius floor in
  `WeakBckwdsDevRowRadialSplitSmallConcentration.lean`): `ν_{p m, t₁; u}` puts mass
  `≥ 1 - η` on the `g_u`-ball `B(p m, ρ)` for `t₁ - u ∈ [τ, 2τ]`, `τ` small, eventually;
* `WeakBckwdsDevRowRadialLocalLowerStatement'` (open): `qⱼ ≥ (3/4) q₀` on
  `[t₁ - 2τ₂, t₁] × B_u(p m, ρ)`, eventually;
* `WeakBckwdsDevRowRadialIntegrableAlongStatement'` (proved here): integrability on the window.

Here `t₁ = Tⱼ + s m`, `j = φ (κ m)`, and `qⱼ` is the almost radial potential of the pole at
scale `1`.

*The scale is uniform.* The window `τ` and the radius `ρ` depend on `z` and on the family. They
enter only the index from which the bounds hold: the time `τ = ζ ℓ²` enters the threshold of
`Prop_extending` through `ζ`, and that threshold is eventually met since the pole tolerances
`max(εⱼ, Dⱼ⁻¹)` tend to `0`. The output scale `r = β ℓ`, with `ℓ = min(√(q₀/2), 1/2)` and
`β = β̄(n, η')`, `η' = min(η, -t₂/2)`, depends only on `q₀`, `t₂` and `η`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, `SurvivalFloorExit*`, `CodimTwoWorldlineEndpointRadiusFloor*`, the
static-limit times clause, a radial mass statement over all band points nor the all-band b1-i
is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (Sp-K′): short-time concentration of `ν_{p m, t₁}` near `p m` along band
families** (Bamler II, `Prop_loc_conc`, as used in the Claim `eq_tdrrm_q_bound`, l.5826–5829).
In the situation of b1-i′, for every regular `z` with `t(z) ∈ (-3, t₂]`, every band family
`(p m, s m)` converging within `C` to `z`, every `ρ > 0` and `η > 0`, there is `τ₁ > 0` such
that for `τ ∈ (0, τ₁]`, eventually, for every `u ∈ [t₁ - 2τ, t₁ - τ]` (`t₁ = Tⱼ + s m`,
`j = φ (κ m)`), the conjugate kernel `ν_{p m, t₁; u}` gives mass `≥ 1 - η` to the `g_u`-ball
`B(p m, ρ)`.

*Why true.* Near the regular point `z` the rows converge smoothly (Bamler II Theorem 9.31), so
the family points have a uniform curvature-radius floor `r₀(z)` at `t₁`, eventually. On
`P(p m, t₁; r₀)` the metrics are uniformly equivalent, and the `H_n`-concentration
(`Var ν_u ≤ H_n (t₁ - u)`), with an `H_n`-centre of `ν_u` within `C √(t₁ - u)` of `p m`
(local Gaussian bounds), gives `ν_u(B(p m, ρ)ᶜ) ≤ C (t₁ - u) / ρ²` for `t₁ - u ≤ c(r₀, ρ)`. The
fixed-slice analogue is `codimTwoTdrrmRatioKernelConcentration_of_centre`.

*Refute verdict.* Survives. Static flat rows: `ν_u` is the Gaussian of variance `2n(t₁ - u)`
centred at `p m`, so `τ₁ ≍ η ρ² / n` works for every family. Regularity of `z` is what makes
`r₀` uniform along the family; `τ₁` depends on `z`, which is allowed. -/
def WeakBckwdsDevRowRadialKernelConcentrationStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₁,
        ∀ᶠ m in atTop,
        ∀ u ∈ Icc ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ)
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m - τ),
          1 - η ≤ (conjugateKernelMeasure
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) u).real
            (riemannianBallOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric u) (p m) ρ)

variable (E) in
/-- **Child (Sp-L′): the almost radial potential is `≥ (3/4) q₀` near the family points**
(the source, l.5827, "locally smooth convergence `qᵢ → q∞`"). In the situation of b1-i′, for
every regular `z` with `t(z) ∈ (-3, t₂]` and every band family `(p m, s m)` converging within
`C` to `z`, there are `ρ, τ₂ > 0` such that eventually, for `u ∈ [t₁ - 2τ₂, t₁]`
(`t₁ = Tⱼ + s m`) and `x` in the `g_u`-ball `B(p m, ρ)`, the almost radial potential of the
pole at scale `1` satisfies `qⱼ(u, x) ≥ (3/4) q₀`.

*Why true.* The band gives `qⱼ(t₁, p m) ≥ q₀` eventually (`qⱼ` at scale `1` is the row radial
function). Near the regular point `z` the rows converge smoothly (Bamler II Theorem 9.31): on a
parabolic neighbourhood of the family points of uniform size `r₀(z)` the metrics are uniformly
equivalent, the pole kernel has a positive floor (so `fⱼ = -log K - (n/2) log(4π(Tⱼ - u))` is
`C¹`-bounded), and `yⱼ` is `C¹`-bounded by interior parabolic estimates. So `|∇qⱼ|` and
`|∂_u qⱼ|` are bounded by `C(z)` there, and `ρ, τ₂ ≍ q₀ / C(z)` work. The fixed-slice
analogue is `codimTwoTdrrmRatioRadialLocalLower`.

*Refute verdict.* Survives. Static flat cone rows: `q = d(·, axis)²` up to `o(1)`, which is
`2√q`-Lipschitz, so `ρ ≍ √q₀` works; `q₀ > 0` is needed. Only the index and `ρ, τ₂` depend on
`z`. -/
def WeakBckwdsDevRowRadialLocalLowerStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ τ₂ : ℝ, 0 < τ₂ ∧ ∀ᶠ m in atTop,
        ∀ u ∈ Icc ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ₂)
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m),
        ∀ x ∈ riemannianBallOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric u) (p m) ρ,
          3 / 4 * q₀ ≤ almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) u x

variable (E) in
/-- **Child (Sp-I′): integrability on the window along band families.** In the situation of
b1-i′, for every regular `z` with `t(z) ∈ (-3, t₂]`, every band family `(p m, s m)`
converging within `C` to `z` and every `τ > 0`, eventually: `x ↦ (qⱼ(u, x))₊` is
`ν_{p m, t₁; u}`-integrable for `u ∈ [t₁ - 2τ, t₁ - τ]`, and `u ↦ ∫ (qⱼ(u, ·))₊ dν_u` is
interval integrable on `[t₁ - 2τ, t₁ - τ]` (`t₁ = Tⱼ + s m`).

*Why true.* Eventually the window lies in `[Tⱼ - Dⱼ, Tⱼ)`, where `yⱼ` and the pole kernel are
jointly smooth, so `(qⱼ)₊` is jointly continuous there; `M` is compact and `ν_u` is a
probability measure, weakly continuous in `u`. Proved below
(`weakBckwdsDevRowRadialIntegrableAlong'`). -/
def WeakBckwdsDevRowRadialIntegrableAlongStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C →
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∀ τ : ℝ, 0 < τ → ∀ᶠ m in atTop,
        (∀ u ∈ Icc ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ)
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m - τ),
          Integrable (fun x => max (almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) u x) 0)
            (conjugateKernelMeasure (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
              (X (L.subsequence (ξ (φ (κ m))))).kernel
              ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) u)) ∧
        IntervalIntegrable (fun u => ∫ x, max (almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) u x) 0
            ∂conjugateKernelMeasure (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
              (X (L.subsequence (ξ (φ (κ m))))).kernel
              ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) u) MeasureTheory.volume
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ)
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m - τ)

variable (E) in
/-- **Child (Sp-M′): the radial mass along band families** (`eq_intint_bigger_la2`, l.5816,
for small `τ'`, at the row level). In the situation of b1-i′, for every regular `z` with
`t(z) ∈ (-3, t₂]` and every band family `(p m, s m)` converging within `C` to `z`, there is
`τ₀ > 0` such that for every `τ ∈ (0, τ₀]`, eventually,
`τ⁻¹ ∫_{t₁-2τ}^{t₁-τ} ∫ (qⱼ)₊ dν_{p m, t₁; u} du ≥ q₀ / 2` (`t₁ = Tⱼ + s m`).

*Why true.* Proved below over (Sp-K′), (Sp-L′) and (Sp-I′)
(`weakBckwdsDevRowRadialMassAlong'_of_children`): `(qⱼ)₊ ≥ (3/4) q₀` on a ball of
`ν_u`-mass `≥ 2/3` and `(qⱼ)₊ ≥ 0` elsewhere. `τ₀` depends on `z`; the bound `q₀ / 2` does
not. -/
def WeakBckwdsDevRowRadialMassAlongStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ κ
        (fun j => y (L.subsequence (ξ j))) s p q₀ G →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₀, ∀ᶠ m in atTop,
        q₀ / 2 ≤ τ⁻¹ * ∫ u in ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ)..
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m - τ),
          ∫ x, max (almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) u x) 0
          ∂conjugateKernelMeasure (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) u

/-! ## The window along a family -/

/-- A lower bound `c` on a Borel set `B` gives `∫ f₊ ≥ c μ(B)` for a finite measure. -/
private theorem integral_max_zero_ge_of_le_on' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsFiniteMeasure μ) (f : α → ℝ) {B : Set α} (hB : MeasurableSet B) {c : ℝ}
    (hf : ∀ x ∈ B, c ≤ f x) (hint : Integrable (fun x => max (f x) 0) μ) :
    c * μ.real B ≤ ∫ x, max (f x) 0 ∂μ := by
  calc c * μ.real B = ∫ _x in B, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, max (f x) 0 ∂μ :=
        setIntegral_mono_on (integrable_const c).integrableOn hint.integrableOn hB
          fun x hx => (hf x hx).trans (le_max_left _ _)
    _ ≤ ∫ x, max (f x) 0 ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun x => le_max_right _ _)

/-- **Along a family converging to `z` with `t(z) ∈ (-3, t₂]`, the window is eventually inside
the row interval.** For every `τ ≥ 0`, eventually `s m ∈ [-4, t₂/2]` and
`Tⱼ - Dⱼ ≤ Tⱼ + s m - 2τ`. -/
theorem eventually_weakBckwdsDev_window_along [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C) {t₂ : ℝ}
    (ht₂ : t₂ < 0) {z : R.flow.SpaceTime} (hzt : (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {s : ℕ → ℝ}
    {p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M}
    (hconv : LimitRowPointsConvergeWithin C κ s p z) (τ : ℝ) :
    ∀ᶠ m in atTop, s m ∈ Icc (-4 : ℝ) (t₂ / 2) ∧
      (X (L.subsequence (ξ (φ (κ m))))).time - D (L.subsequence (ξ (φ (κ m)))) ≤
        (X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * τ := by
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hσ : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  filter_upwards [hs.eventually (lt_mem_nhds (by linarith [hzt.1] : (-4 : ℝ) < z.time)),
    hs.eventually (gt_mem_nhds (by linarith [hzt.2] : (z.time : ℝ) < t₂ / 2)),
    (h.window_tendsto.comp hσ).eventually_ge_atTop (4 + 2 * τ)] with m h1 h2 h3
  have h3' : 4 + 2 * τ ≤ D (L.subsequence (ξ (φ (κ m)))) := h3
  exact ⟨⟨h1.le, h2.le⟩, by linarith⟩

/-! ## (Sp-I′) is proved -/

variable (E) in
/-- **Child (Sp-I′), proved.** -/
theorem weakBckwdsDevRowRadialIntegrableAlong' :
    WeakBckwdsDevRowRadialIntegrableAlongStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim t₂ ht₂ z hzt κ s p hκ hconv τ hτ
  filter_upwards [eventually_weakBckwdsDev_window_along h L hξ hD hlim ht₂ hzt hκ hconv τ]
    with m hm
  obtain ⟨hs, hwin⟩ := hm
  set Xj := X (L.subsequence (ξ (φ (κ m)))) with hXj
  have hks := h.kernel_start (L.subsequence (ξ (φ (κ m))))
  have hDle : Xj.kernelStart ≤ Xj.time + s m - 2 * τ := hks.trans hwin
  have hs0 : s m < 0 := by linarith [hs.2]
  have hab : Xj.time + s m - 2 * τ ≤ Xj.time + s m - τ := by linarith
  have hwy : Icc (Xj.time + s m - 2 * τ) (Xj.time + s m - τ) ⊆
      Icc (Xj.time - D (L.subsequence (ξ (φ (κ m))))) Xj.time :=
    Icc_subset_Icc hwin (by linarith)
  have hbefore : Icc (Xj.time + s m - 2 * τ) (Xj.time + s m - τ) ⊆ Ico Xj.kernelStart Xj.time :=
    fun u hu => ⟨hDle.trans hu.1, by linarith [hu.2]⟩
  have hys (i : Fin (n - 2)) :=
    (h.smooth (L.subsequence (ξ (φ (κ m)))) i).mono (prod_mono hwy Subset.rfl)
  have hq' := almostRadialPotential_contMDiffOn Xj.isKernel le_rfl hbefore hys 1
    Xj.data.basepoint
  have hF : ContinuousOn (Function.uncurry fun u x => max (almostRadialPotential
      Xj.data.S.base.metric Xj.kernel Xj.time 1 Xj.data.basepoint
      (y (L.subsequence (ξ (φ (κ m))))) u x) 0)
      (Icc (Xj.time + s m - 2 * τ) (Xj.time + s m - τ) ×ˢ univ) :=
    continuous_max.comp_continuousOn
      (hq'.continuousOn.prodMk (continuousOn_const (c := (0 : ℝ))))
  have hst' : Xj.kernelStart < Xj.time + s m := by linarith
  refine ⟨fun u hu => ?_, ?_⟩
  · have hP := Xj.isKernel.isProbabilityMeasure_conjugate (hDle.trans hu.1)
      (show u ≤ Xj.time + s m by linarith [hu.2]) (show Xj.time + s m ≤ Xj.time by linarith)
      (p m)
    have hc : Continuous fun x => max (almostRadialPotential
        Xj.data.S.base.metric Xj.kernel Xj.time 1 Xj.data.basepoint
        (y (L.subsequence (ξ (φ (κ m))))) u x) 0 := by
      rw [← continuousOn_univ]
      exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨hu, mem_univ x⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hg := Xj.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (h.regular (L.subsequence (ξ (φ (κ m)))))
    have hcont := Xj.isKernel.continuousOn_conjugate_moving_integral hg hst'
      (show Xj.time + s m ≤ Xj.time by linarith) (p m)
      (fun u hu => ⟨hDle.trans hu.1, by linarith [hu.2]⟩) _ hF
    exact (hcont.mono (uIcc_of_le hab).le).intervalIntegrable

/-! ## The assemblies -/

/-- **Child (Sp-M′) over (Sp-K′), (Sp-L′) and (Sp-I′).** With `η = 1/3`,
`∫ (qⱼ)₊ dν_u ≥ (3/4) q₀ · (2/3) = q₀ / 2` at each `u` of the window, and the time average
over `[t₁ - 2τ, t₁ - τ]` is then `≥ q₀ / 2`. -/
theorem weakBckwdsDevRowRadialMassAlong'_of_children
    (hK : WeakBckwdsDevRowRadialKernelConcentrationStatement'.{u} E)
    (hC : WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E)
    (hI : WeakBckwdsDevRowRadialIntegrableAlongStatement'.{u} E) :
    WeakBckwdsDevRowRadialMassAlongStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂
    z hz hzt κ s p hκ hconv hband
  obtain ⟨ρ, hρ, τ₂, hτ₂, hlow⟩ := hC n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    q₀ G t₂ hq₀ ht₂ z hz hzt κ s p hκ hconv hband
  obtain ⟨τ₁, hτ₁, hconc⟩ := hK n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    q₀ G t₂ hq₀ ht₂ z hz hzt κ s p hκ hconv hband ρ hρ (1 / 3) (by norm_num)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hττ₂ : τ ≤ τ₂ := hτ.2.trans (min_le_right _ _)
  filter_upwards [hconc τ ⟨hτ0, hτ.2.trans (min_le_left _ _)⟩, hlow,
    hI n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim t₂ ht₂ z hzt κ s p hκ hconv τ hτ0,
    eventually_weakBckwdsDev_window_along h L hξ hD hlim ht₂ hzt hκ hconv τ]
    with m hci hli hmi hwm
  obtain ⟨hs, hwin⟩ := hwm
  set Xj := X (L.subsequence (ξ (φ (κ m)))) with hXj
  have hks := h.kernel_start (L.subsequence (ξ (φ (κ m))))
  have hDle : Xj.kernelStart ≤ Xj.time + s m - 2 * τ := hks.trans hwin
  have hab : Xj.time + s m - 2 * τ ≤ Xj.time + s m - τ := by linarith
  have hpt' : ∀ u ∈ Icc (Xj.time + s m - 2 * τ) (Xj.time + s m - τ), q₀ / 2 ≤
      ∫ x, max (almostRadialPotential Xj.data.S.base.metric Xj.kernel Xj.time 1
        Xj.data.basepoint (y (L.subsequence (ξ (φ (κ m))))) u x) 0
        ∂conjugateKernelMeasure Xj.data.S.base.metric Xj.kernel (Xj.time + s m) (p m) u := by
    intro u hu
    have hP := Xj.isKernel.isProbabilityMeasure_conjugate (hDle.trans hu.1)
      (show u ≤ Xj.time + s m by linarith [hu.2])
      (show Xj.time + s m ≤ Xj.time by linarith [hs.2]) (p m)
    have hB : MeasurableSet (riemannianBallOf (Xj.data.S.base.metric u) (p m) ρ) :=
      (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).measurableSet
    have hmain := integral_max_zero_ge_of_le_on' _ inferInstance _ hB
      (hli u ⟨by linarith [hu.1], by linarith [hu.2]⟩) (hmi.1 u hu)
    have hmass := hci u hu
    nlinarith
  have hconst : ∫ _u in (Xj.time + s m - 2 * τ)..(Xj.time + s m - τ), q₀ / 2 =
      τ * (q₀ / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hmi.2 hpt'
  rw [hconst] at hmono
  calc q₀ / 2 = τ⁻¹ * (τ * (q₀ / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ0.le)

/-- **Child (Sp′) over the radial mass along band families**, through the proved
`exists_strongSplittingMap_succ_of_almostRadial` at the pole `(pⱼ, Tⱼ)` at scale `1` and the
proved transport ball (`weakBckwdsDevRowRadialTransportBall` at `t₂/2`). The scale
`r = β ℓ` does not depend on `z`; the window `τ` of (Sp-M′) enters only the index. -/
theorem weakBckwdsDevRowRadialSplitSmall'_of_massAlong
    (hmass : WeakBckwdsDevRowRadialMassAlongStatement'.{u} E) :
    WeakBckwdsDevRowRadialSplitSmallStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂ η hη
  obtain ⟨A, hA, hAev⟩ := weakBckwdsDevRowRadialTransportBall E n hn hn2 Y X D ε y U ψ h t L
    ξ hξ hD q₀ G (t₂ / 2) hq₀ (by linarith)
  set ℓ := min (Real.sqrt (q₀ / 2)) (1 / 2) with hℓdef
  have hℓ : ℓ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (Real.sqrt_pos.2 (by linarith)) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have hℓq : ℓ ^ 2 ≤ q₀ / 2 := by
    have h1 : ℓ ^ 2 ≤ Real.sqrt (q₀ / 2) ^ 2 :=
      pow_le_pow_left₀ hℓ.1.le (min_le_left _ _) 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  obtain ⟨η', hη'0, hη'η, hη't⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ -t₂ / 2 :=
    ⟨min η (-t₂ / 2), lt_min hη.1 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hw := splittingExtensionWeakTolerance_spec hη'0
  have hβspec := splittingExtensionScaleFactor_spec (Module.finrank ℝ E)
    ⟨hw.1.1, hw.1.2.trans (by norm_num)⟩
  set β := splittingExtensionScaleFactor (Module.finrank ℝ E)
    (splittingExtensionWeakTolerance η') with hβdef
  have hβ : 0 < β := hβspec.1.1
  have hβ1 : β ≤ 1 := hβspec.1.2.trans (hw.1.2.trans (by norm_num))
  refine ⟨β * (ℓ * 1), ⟨mul_pos hβ (by linarith [hℓ.1]), ?_⟩,
    fun z hz hzt κ s p hκ hconv hband => ?_⟩
  · rw [mul_one]
    nlinarith [mul_le_mul hβ1 hℓ.2.le hℓ.1.le zero_le_one]
  obtain ⟨τ₀, hτ₀, hM⟩ := hmass n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    q₀ G t₂ hq₀ ht₂ z hz hzt κ s p hκ hconv hband
  have hnpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hℓsq : 0 < ℓ ^ 2 := by nlinarith [hℓ.1]
  set τ := min τ₀ (ℓ ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) with hτdef
  have hτ : 0 < τ := lt_min hτ₀ (by positivity)
  have hτle : τ ≤ ℓ ^ 2 / (8 * (Module.finrank ℝ E : ℝ)) := min_le_right _ _
  set ζ := τ / ℓ ^ 2 with hζdef
  have hζ : 0 < ζ := div_pos hτ hℓsq
  have hthr := (splittingExtensionThreshold_spec (Module.finrank ℝ E) Y A hη'0 hℓ.1 hβ
    hζ).2.2.2.1
  have hφκ : Tendsto (fun m => φ (κ m)) atTop atTop := (hlim.1.comp hκ).tendsto_atTop
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hmax : Tendsto (fun i => max (ε i) (D i)⁻¹) atTop (𝓝 0) := by
    have h0 := h.tolerance_tendsto.max (tendsto_inv_atTop_zero.comp h.window_tendsto)
    rwa [max_self] at h0
  have hδev := ((hmax.comp hσ).comp hφκ).eventually (gt_mem_nhds (lt_min hthr one_pos))
  have hidx : ((n : ℤ) - 1).toNat = n - 2 + 1 := by omega
  filter_upwards [hφκ.eventually hAev, hM τ ⟨hτ, min_le_left _ _⟩, hδev,
    ((h.window_tendsto.comp hσ).comp hφκ).eventually_ge_atTop 4,
    eventually_weakBckwdsDevRowBand_of_family h L hξ hD hq₀ ht₂ hzt hconv hband]
    with m hAj hτj hδj hDj hb
  set j := φ (κ m) with hjdef
  have hDj' : (4 : ℝ) ≤ D (L.subsequence (ξ j)) := hDj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hs := hb.1
  have hδj' : max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹ <
      min (splittingExtensionThreshold (Module.finrank ℝ E) Y A η' ℓ β ζ) 1 := hδj
  set δ' := max (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹ with hδ'def
  have hεpos := h.tolerance_pos (L.subsequence (ξ j))
  have hδ'pos : 0 < δ' := lt_of_lt_of_le hεpos (le_max_left _ _)
  have hδ'1 : δ' < 1 := hδj'.trans_le (min_le_right _ _)
  have hδ'θ : δ' ≤ splittingExtensionThreshold (Module.finrank ℝ E) Y A η' ℓ β ζ :=
    hδj'.le.trans (min_le_left _ _)
  have hDpos : 0 < D (L.subsequence (ξ j)) := by linarith
  have h₀ : (X (L.subsequence (ξ j))).time ∈
      Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time :=
    ⟨by linarith, le_rfl⟩
  have h₁ : (X (L.subsequence (ξ j))).time + s m ∈
      Icc (X (L.subsequence (ξ j))).kernelStart (X (L.subsequence (ξ j))).time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha : (X (L.subsequence (ξ j))).kernelStart ≤
      splittingStart (X (L.subsequence (ξ j))).time δ' 1 := by
    have hδ'inv : δ'⁻¹ ≤ D (L.subsequence (ξ j)) :=
      (inv_le_comm₀ hδ'pos hDpos).mpr (le_max_right _ _)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hy := (h.split (L.subsequence (ξ j))).mono hεpos
    (le_max_left (ε (L.subsequence (ξ j))) (D (L.subsequence (ξ j)))⁻¹)
  have hss := (h.selfsimilar (L.subsequence (ξ j))).mono (le_max_left _ _) hδ'1
  have hst := ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    (h.static (L.subsequence (ξ j)))).mono (le_max_left _ _) hδ'1
  have hτrange : τ ∈ Icc (ζ * (ℓ * 1) ^ 2)
      ((ℓ * 1) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) := by
    rw [mul_one]
    refine ⟨?_, hτle⟩
    rw [hζdef, div_mul_cancel₀ _ hℓsq.ne']
  have hanchor : -Y ≤ pointedNashEntropy (X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time - 1 ^ 2)
      (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint := by
    rw [one_pow]
    exact h.entropy _
  have hbefore : (X (L.subsequence (ξ j))).time + s m ≤
      (X (L.subsequence (ξ j))).time - η' * 1 ^ 2 := by
    rw [one_pow, mul_one]
    linarith [hs.2]
  have key := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := ((X (L.subsequence (ξ j))).data.basepoint, ⟨_, h₀⟩))
    (p₁ := (p m, ⟨_, h₁⟩)) (A := A) (τ := τ)
    hy hss hst (X (L.subsequence (ξ j))).data.isSolution (X (L.subsequence (ξ j))).isKernel
    ((X (L.subsequence (ξ j))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (h.regular _))
    ha (fun u hu => h.regular _ ⟨hu.1.le, hu.2.le⟩)
    hη'0 hβ le_rfl hℓ hζ hδ'θ hanchor hbefore hτrange
  obtain ⟨v, hv⟩ := key (by rw [mul_one]; exact hAj (p m) (s m) hb h₀ h₁)
    (by rw [mul_one]; exact hℓq.trans hτj)
  unfold IsStronglySplit
  rw [hidx]
  exact ⟨v, hv.mono hη'0 hη'η⟩

/-- **Child (Sp′) over the two open local children** (Sp-K′) and (Sp-L′); (Sp-I′) is
proved. -/
theorem weakBckwdsDevRowRadialSplitSmall'_of_children
    (hK : WeakBckwdsDevRowRadialKernelConcentrationStatement'.{u} E)
    (hC : WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E) :
    WeakBckwdsDevRowRadialSplitSmallStatement'.{u} E :=
  weakBckwdsDevRowRadialSplitSmall'_of_massAlong
    (weakBckwdsDevRowRadialMassAlong'_of_children hK hC (weakBckwdsDevRowRadialIntegrableAlong' E))

end RicciFlow.Bamler.Structure
