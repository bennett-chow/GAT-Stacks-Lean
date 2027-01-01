/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDerivIdentity

/-! # The smallness of the time derivatives at one regular point over two defect children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = Δy∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31.

`weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defects` proves the frozen child
`WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`
(`WeakBckwdsDevRowRadialDriftAtRegularSplit.lean`) over two children, the pointwise smallness of
the two defects in the derivative identities of `WeakBckwdsDevRowRadialDerivIdentity.lean`:

* `WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`: the kernel defect
  `-4(f - W) + 4u (∂_u K)/K + 2n` is small at `(p m, Tⱼ + v m)`;
* `WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`: the splitting pairing
  `Σₖ yₖ Δyₖ` is small at `(p m, Tⱼ + v m)`.

The assembly is the identity `∂_u q = (kernel defect) - 2 Σ yΔy`, `∂_u |y|² = 2 Σ yΔy`
(`weakBckwdsDevRowRadial_hasDerivAt`, eventually, at slab times in `(-3, 0)`), read through
`HasDerivAt.deriv`, with the children at `η / 3`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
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
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **The kernel defect is small at families converging to one regular point** (Bamler III,
l.5753 at the row level: `∂_𝔱 (4τ(f∞ - W)) = 0` on the static cone limit; Bamler II
Theorem 9.31). In the setting of `WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`, for every
`η > 0`, eventually in `m`, under the band at `(p m, Tⱼ + v m)`, the kernel defect
`LimitRow.radialKernelDefect = -4(fⱼ - W) + 4u (∂_u K)/K + 2n` at `(p m, v m)` has size `≤ η`.

*Why true (route).* On a Ricci flow `∂_u K = -ΔK + RK`, so the defect is
`-4τR + 4(τ(R + Δfⱼ) - n/2) - 4wⱼ` (`τ = -u`, `wⱼ` the pointwise Perelman defect,
`W = 𝒩_{p,T}(1)`). The `εⱼ`-static bound makes `R` small and the `εⱼ`-selfsimilar bound makes
`R + Δf - n/(2τ)` and `wⱼ` small in weighted `L¹`/`L²` on the slab; near the regular point `z`
the rows converge smoothly (Theorem 9.31, `SliceConvergence.chart_spacetime_data` through the
`σ`-window) with a kernel floor, so uniform derivative bounds upgrade this to pointwise
smallness at `(p m, Tⱼ + v m)`, which eventually lies in the image of a compact neighbourhood of
`z`. Flat static Gaussian check: `f = |x|²/(4τ)`, `W = 0`, `(∂_u K)/K = Δf - |∇f|²`, and the
defect is `-|x|²/τ + |x|²/τ - 2n + 2n = 0`. -/
def WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement' : Prop :=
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
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ q₁ G₁ η : ℝ, 0 < q₁ → 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ᶠ m in atTop,
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (p m) →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m) ≤ G₁ →
      |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m) (v m)| ≤ η

variable (E) in
/-- **The splitting pairing is small at families converging to one regular point** (Bamler III,
l.5753 at the row level: `∂_𝔱 y∞ = Δy∞ = 0`; Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`, for every `η > 0`, eventually in `m`,
under the band at `(p m, Tⱼ + v m)`, the pairing `Σₖ yₖ Δyₖ` at `(p m, Tⱼ + v m)` has size
`≤ η`.

*Why true (route).* The strong splitting bound makes `∇²yₖ`, hence `Δyₖ = ∂_t yₖ`, small in
weighted `L²` on the slab; near the regular point `z` the rows and the `yₖ` are uniformly smooth
(Theorem 9.31 and parabolic interior estimates, `SliceConvergence.chart_spacetime_data` through
the `σ`-window), and `yₖ(p m, Tⱼ + v m)` stays bounded (it converges to the limit coordinate of
`z`), so `Σ yₖ Δyₖ → 0` pointwise. Flat check: linear `yₖ` have `Δyₖ = 0`. -/
def WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement' : Prop :=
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
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ q₁ G₁ η : ℝ, 0 < q₁ → 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ᶠ m in atTop,
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (p m) →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m) ≤ G₁ →
      |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).splitLapPairing
        (y (L.subsequence (ξ (φ (κ m))))) (p m) (v m)| ≤ η

/-! ## The assembly -/

/-- **The smallness of the time derivatives at one regular point over the two defect
children.** Eventually `v m ∈ (-3, 0)` and the row index `φ (κ m)` is large, so
`∂_u q = (kernel defect) - 2 Σ yΔy` and `∂_u |y|² = 2 Σ yΔy` at `v m`
(`weakBckwdsDevRowRadial_hasDerivAt`); the children at `η / 3` give
`|∂_u q| ≤ η/3 + 2η/3` and `|∂_u |y|²| ≤ 2η/3`. -/
theorem weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defects
    (hker : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hsplit : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ η
    hq₁ hη z hz κ p hκ hconv v hv
  have hη3 : 0 < η / 3 := by positivity
  have hvI : ∀ᶠ m in atTop, v m ∈ Ioo (-3 : ℝ) 0 :=
    hv.eventually (Ioo_mem_nhds (by linarith [hz.1]) hz.2)
  filter_upwards [hker n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      q₁ G₁ (η / 3) hq₁ hη3 z hz κ p hκ hconv v hv,
    hsplit n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      q₁ G₁ (η / 3) hq₁ hη3 z hz κ p hκ hconv v hv,
    (hlim.1.comp hκ).tendsto_atTop.eventually (weakBckwdsDevRowRadial_hasDerivAt h L hξ hD),
    hvI] with m h1 h2 h3 h4
  intro hq hf
  obtain ⟨hd1, hd2⟩ := h3 (p m) (v m) h4
  have hk := h1 hq hf
  have hs := h2 hq hf
  simp only [Function.comp_apply] at hd1 hd2 hk hs ⊢
  rw [hd1.deriv, hd2.deriv]
  constructor
  · calc _ ≤ |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m) (v m)| +
          |2 * (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).splitLapPairing
            (y (L.subsequence (ξ (φ (κ m))))) (p m) (v m)| := abs_sub _ _
      _ ≤ η := by rw [abs_mul, abs_two]; linarith
  · rw [abs_mul, abs_two]
    linarith

end RicciFlow.Bamler.Structure
