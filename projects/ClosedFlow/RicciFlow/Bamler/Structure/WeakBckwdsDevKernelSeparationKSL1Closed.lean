/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevTimewisePoleBridgeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevTimewiseKernelW1Proof
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationPassageCaptureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationRouteRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsDevLimitCoreBaseMomentProof

/-! # (KS-L1) assembled: the slab passage over the Bamler II capture (B3-c) alone (job J706)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7200 and 7239–7277.

Assembly of the proved children of (KS-L1) `WeakBckwdsDevKernelSeparationSlabPassageStatement`:

* (P3-a1′) `WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'` from J665's glue
  over (TW-a) `weakBckwdsDevTimewiseRowMapDist` (J672), (TW-b)
  `weakBckwdsDevTimewiseKernelConvergence` (J687) and (TW-c)
  `weakBckwdsDevTimewisePoleConvergence` (J695):
  `weakBckwdsDevKernelSeparationFixedTimeWeakConvergence'`.
* (P3′) `WeakBckwdsDevKernelSeparationFixedTimePassageStatement'` from J652's glue over (P3-a1′)
  and the proved McShane step (P3-a2): `weakBckwdsDevKernelSeparationFixedTimePassage'`.
* (KS-L1) from J652's primed glue over (P1), the proved (P2)
  `weakBckwdsDevKernelSeparationEarlierTime` (J627) and (P3′). (P1) is J636's
  `weakBckwdsDevKernelSeparationPassageCapture_of_farPointCapture`, which takes the Bamler II
  capture (B3-c) `WeakBckwdsDevSlabFarPointCaptureStatement` as an explicit hypothesis; (B3-c)
  is already a binder of every hDevWA closer. So (KS-L1) is CLOSED OVER (B3-c) ONLY:
  `weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture'`.
* hKSL (KS-L) over (B3-c) and (KC) by J654's collar glue, and J654's collar closer of hDevWA
  with the (KS-L1) binder discharged.

**Task 2 (split): (KC-b-m)** `WeakBckwdsDevLimitCoreNeighbourhoodMassStatement` (J679) ⇐
* (KC-b-m1) `WeakBckwdsDevLimitGaussRadiusSublevelMassStatement`: a sublevel set `{ρ ≤ R}` of
  the Gaussian radius carries `ν_s`-mass `≥ c > 0` (Nash entropy / Gaussian concentration);
* (KC-b-m2) `WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement`: every point of
  `{ρ ≤ R}` is within `C(r₁, R)` of the core `𝒦_s(r₁)` (radial segment in `ℛ`, `d ≤` length).
Glue `weakBckwdsDevLimitCoreNeighbourhoodMass_of_children` (monotonicity of `ν_s`), and
(KC-b) over the two children.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1 or any spine box. No statement uses `d_s|ℛ = d_g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(P3-a1′) closed**: J665's glue over the proved (TW-a), (TW-b), (TW-c). -/
theorem weakBckwdsDevKernelSeparationFixedTimeWeakConvergence' :
    WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'.{u} E :=
  weakBckwdsDevKernelSeparationFixedTimeWeakConvergence'_of_children
    weakBckwdsDevTimewiseRowMapDist weakBckwdsDevTimewiseKernelConvergence
    weakBckwdsDevTimewisePoleConvergence

/-- **(P3′) closed**: J652's glue over (P3-a1′) and the proved McShane step (P3-a2). -/
theorem weakBckwdsDevKernelSeparationFixedTimePassage' :
    WeakBckwdsDevKernelSeparationFixedTimePassageStatement'.{u} E :=
  weakBckwdsDevKernelSeparationFixedTimePassage'_of_weakConvergence'
    weakBckwdsDevKernelSeparationFixedTimeWeakConvergence'

/-- **(KS-L1) over (B3-c) alone**: J652's primed glue over (P1) ⇐ (B3-c) (J636), the proved
(P2) (J627) and the closed (P3′). -/
theorem weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture'
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E :=
  weakBckwdsDevKernelSeparationSlabPassage_of_children'
    (weakBckwdsDevKernelSeparationPassageCapture_of_farPointCapture hB3c)
    weakBckwdsDevKernelSeparationEarlierTime weakBckwdsDevKernelSeparationFixedTimePassage'

/-- **hKSL (KS-L) over (B3-c) and (KC)**: J654's collar glue with (KS-L1) discharged. -/
theorem weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_farPointCapture_collar
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKC : WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E :=
  weakBckwdsDevStaticConeBaseKernelSeparationSlab_of_collar
    (weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture' hB3c) hKC

/-- **hDevWA over eight leaves**: J654's `weakBckwdsFlatDevelopmentWA_of_bandEightLeavesCollar`
with the (KS-L1) binder discharged. Open binders: hB2, hsv_band, hFS (b-1′), (BM-Q), (BM-L),
(BM-F), hB3c, (KC). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEightLeavesCollar'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKC : WeakBckwdsDevKernelSeparationLimitCollarStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandEightLeavesCollar hB2 hsb hFS hQ hL hF hB3c
    (weakBckwdsDevKernelSeparationSlabPassage_of_farPointCapture' hB3c) hKC

/-! ## Task 2: (KC-b-m) split -/

variable (E) in
/-- **Child (KC-b-m1): a Gaussian-radius sublevel set carries mass** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7186–7199). Row data of (KC). There are `R` and `c > 0`,
independent of the slab limit, such that along every slab limit, for the singleton point `o` at
time `0` and every `s ∈ [-132, 0]`, `ν_s({ρ(o; s, ·) ≤ R}) ≥ c`, with
`ρ = weakBckwdsDevGaussRadius`.

*Why true.* Off `ℛ_s` (and wherever `K(o; ·) = 0`) `ρ = 0 ≤ R`. On `ℛ_s`, `ν_s = K(o; ·) dg`
and `ρ² = max(4τ f, 0)` with `f = -log((4πτ)^{n/2} K)`, so
`∫ ρ² dν_s ≤ 4τ (𝒩_o(τ) + n/2) + 4τ ∫ f₋ dν_s ≤ 2nτ + 4τ C(Y)` (`𝒩 ≤ 0`, heat kernel upper
bound `f ≥ -C(Y)`), `τ ≤ 132`; Markov gives `c = 1/2` for `R² = 2(264 n + 528 C(Y))`.
Equivalently via (F2-a): `ρ² = 4τW∞ + Q`, Gaussian concentration of `Q`. At `s = 0`, `ρ = 0`.
*Size:* 80–150.

*Model check.* Static `ℝⁿ`: `ρ(w) = |w|`, `ν_s = N(0, 2τ I)`, `ν_s(|w| ≤ (528 n)^{1/2}) ≥ 1/2`. -/
def WeakBckwdsDevLimitGaussRadiusSublevelMassStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ R c : ℝ, 0 < c ∧
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
    c ≤ (Rl.conjugate.probability s : Measure (Rl.flow.Slice s)).real
      {w | weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ≤ R}

variable (E) in
/-- **Child (KC-b-m2): Gaussian-radius sublevel points are near the core** (Bamler III,
`Lem_weak_bckwds_pseudo`, l.7186–7199). Row data of (KC). For every `r₁ ≥ 0` and `R` there is
`C`, independent of the slab limit, such that along every slab limit, for the singleton point
`o` at time `0`, every `s ∈ [-132, 0]` and every `w` with `ρ(o; s, w) ≤ R`,
`d_s(w, 𝒦_s(r₁)) ≤ C`. (`Metric.infDist w ∅ = 0`, so an empty core is harmless.)

*Why true.* If `w ∉ ℛ` or `K(o; w) = 0`, then `ρ(w) = 0 ≤ r₁`, so `w ∈ 𝒦`. On `ℛ_s`, (F2-a)
gives `ρ² = 4τW∞ + Q`, `Q = r² + |y∞|²` the squared distance to the apex line, `|W∞| ≤ C(Y)`.
If `r₁² < 4τW∞` the core is empty. Otherwise the apex point (`r = 0`, `y∞ = 0`) has
`ρ² ≤ max(4τW∞, 0) ≤ r₁²` (or `ρ = 0` there if it is singular), so it lies in `𝒦`, and the
straight segment from `w` to it runs in `ℛ` except at its end, so
`d_s(w, 𝒦) ≤ Q(w)^{1/2} ≤ (R² + 528 C(Y))^{1/2}` (`d_s ≤` length of curves in `ℛ`, closedness).
Upper bounds on `d_s` only; no `d_s|ℛ = d_g`. *Size:* 100–200.

*Model check.* Static `ℝⁿ`: `𝒦 = B(0, r₁)`, `d(w, 𝒦) = (|w| - r₁)₊ ≤ R`. Static cone
`C(S¹_θ) × ℝⁿ⁻²`: the axis lies in `𝒦`, `d(w, 𝒦) ≤ (r² + |y|²)^{1/2}(w) ≤ (R² + 528 Y)^{1/2}`. -/
def WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ r₁ R : ℝ, 0 ≤ r₁ → ∃ C : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) →
  ∀ w : Rl.flow.Slice s, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ≤ R →
    Metric.infDist w (weakBckwdsDevLimitCore Rl n o s r₁) ≤ C

/-- **(KC-b-m) over (KC-b-m1) and (KC-b-m2).** The sublevel set `{ρ ≤ R}` of (KC-b-m1) lies in
the closed `C`-neighbourhood of the core by (KC-b-m2); monotonicity of `ν_s`. -/
theorem weakBckwdsDevLimitCoreNeighbourhoodMass_of_children
    (hm1 : WeakBckwdsDevLimitGaussRadiusSublevelMassStatement.{u} E)
    (hm2 : WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement.{u} E) :
    WeakBckwdsDevLimitCoreNeighbourhoodMassStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁ hr₁
  obtain ⟨R, c, hc, hM⟩ := hm1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C, hC⟩ := hm2 n hdim h2n Y X D ε y U ψ hrows t ht L hL r₁ R hr₁
  refine ⟨C, c, hc, fun ξ hξ hD κ₀ Rl Cr hlim o ho s hs => ?_⟩
  refine (hM ξ hξ hD κ₀ Rl Cr hlim o ho s hs).trans (measureReal_mono fun w hw => ?_)
  exact hC ξ hξ hD κ₀ Rl Cr hlim o ho s hs w hw

/-- **(KC-b) over (KC-b-m1) and (KC-b-m2)**: J679's glue with (KC-b-m) from the two children. -/
theorem weakBckwdsDevLimitCoreBaseMoment_of_sublevel
    (hm1 : WeakBckwdsDevLimitGaussRadiusSublevelMassStatement.{u} E)
    (hm2 : WeakBckwdsDevLimitGaussRadiusSublevelCoreDistanceStatement.{u} E) :
    WeakBckwdsDevLimitCoreBaseMomentStatement.{u} E :=
  weakBckwdsDevLimitCoreBaseMoment_of_children
    (weakBckwdsDevLimitCoreNeighbourhoodMass_of_children hm1 hm2)

end RicciFlow.Bamler.Structure
