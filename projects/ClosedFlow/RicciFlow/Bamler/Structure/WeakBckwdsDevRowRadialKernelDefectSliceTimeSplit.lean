/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDerivSmallAtRegularSplit

/-! # The kernel defect at one regular point over a slice child and a time child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 q∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31.

`weakBckwdsDevRowRadialKernelDefectSmallAtRegular'_of_sliceTime` proves the frozen child
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`
(`WeakBckwdsDevRowRadialDerivSmallAtRegularSplit.lean`) over two band-free children, splitting
the kernel defect at `(p m, v m)` at the slice `t(z)` where the points `p m` converge:

* `WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'` (slice): the kernel defect at
  `(p m, t(z))` is small;
* `WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'` (time): the kernel defects at
  `(p m, v m)` and at `(p m, t(z))` are close, for `v m → t(z)`.

Each child is used at `η / 2`; the band hypotheses of the frozen child are not needed.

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
/-- **The kernel defect is small at the slice of a regular point** (Bamler III, l.5753 at the row
level; Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`, without the band: for every
`η > 0`, eventually in `m`, the kernel defect `-4(fⱼ - W) + 4u (∂_u K)/K + 2n` at
`(p m, u = t(z))`, the slice at which the points `p m` converge to `z`, has size `≤ η`.

*Why true (route).* With `τ = -u`, the defect is `-4(fⱼ - W) - 4τ ∂_τ fⱼ`, and on a Ricci flow
`∂_τ fⱼ = Δfⱼ - |∇fⱼ|² + R - n/(2τ)`, so the defect is
`-4τ(Δfⱼ - |∇fⱼ|² + R - n/(2τ)) - 4(fⱼ - W)`. Near `z` the rows converge smoothly at the slice
`t(z)` (`limitRowSliceEngine`, `SliceConvergence.chart_spacetime_data`: the kernel with a floor
is uniformly smooth in `(σ, w)`), along every subsequence a further subsequence has
`fⱼ → f∞` in `C²_loc` and `∂_τ fⱼ → ∂_τ f∞`; the `εⱼ`-static and `εⱼ`-selfsimilar bounds pass to
the limit where the kernel floor holds, giving `R∞ = 0`, `τΔf∞ = n/2` and
`τ|∇f∞|² = f∞ - W∞`, with `W∞ = lim 𝒩_{p,T}(1)` (the Nash entropy is almost constant on the
selfsimilar slab). Hence the limit defect is `-4τ(n/(2τ) - (f∞ - W∞)/τ - n/(2τ)) - 4(f∞ - W∞)
= 0`. The points are captured in a chart image of a compact neighbourhood of `z` at the slice
`t(z)`; the sub-subsequence principle removes the subsequences.

*Refute verdict.* Survives. Flat static Gaussian: `f = |x|²/(4τ)`, `W = 0`, defect
`-|x|²/τ + |x|²/τ - 2n + 2n = 0`. Static flat cone `C(S¹_L) × ℝⁿ⁻²` with the pole at the
vertex: `f = r²/(4τ) - log(2π/L)`, `W = -log(2π/L)`, defect `0` off the axis. The entropy is
read at scale `1` but is asymptotically scale-independent on the selfsimilar slab. -/
def WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement' : Prop :=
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
  ∀ η : ℝ, 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ᶠ m in atTop,
      |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m)
        ((z : R.flow.SpaceTime).time : ℝ)| ≤ η

variable (E) in
/-- **The kernel defect at one regular point moves little in time** (Bamler II Theorem 9.31,
through the `σ`-window). In the setting of
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'`, without the band: for slab times
`v m → t(z)` and every `η > 0`, eventually in `m`, the kernel defects at `(p m, v m)` and at
`(p m, t(z))` differ by at most `η`.

*Why true (route).* `SliceConvergence.chart_spacetime_data` makes
`(σ, w) ↦ Kⱼ(pⱼ, Tⱼ; L.chart (c.symm w), Tⱼ + t(z) + σ)` uniformly smooth with a positive floor
on `(-ρ, ρ) × U`; the point `p m` is captured in the chart image of a compact subset of `U` at
the slice `t(z)`. The defect `-4(fⱼ - W) + 4u (∂_u K)/K + 2n` is a smooth function of `u`, `K`
and `∂_u K` (`fⱼ = -log K - (n/2) log(-4πu)`, `W` constant in `u`), with `K ≥ c₀` and
`u ∈ [-3 + δ, -δ]`, so it is uniformly Lipschitz in `u` along the fixed row point `p m`, and the
difference is `≤ A |v m - t(z)| → 0`. The kernel rate `∂_u K = -ΔK - ½ tr(∂_t g) K` is the
`σ`-derivative of the kernel in the window (`IsEvolvingHeatKernel.adjoint_hasDerivAt`).

*Refute verdict.* Survives. Static flat Gaussian: the defect is `0` at every time. The
constants `ρ`, `c₀`, `A` depend on `z` and enter only the eventual index. -/
def WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement' : Prop :=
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
  ∀ η : ℝ, 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ᶠ m in atTop,
      |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m) (v m) -
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m)
          ((z : R.flow.SpaceTime).time : ℝ)| ≤ η

/-! ## The assembly -/

/-- **The kernel defect at one regular point over the slice child and the time child**, each at
`η / 2`; the band is not used. -/
theorem weakBckwdsDevRowRadialKernelDefectSmallAtRegular'_of_sliceTime
    (hslice : WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'.{u} E)
    (htime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E) :
    WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ η
    _hq₁ hη z hz κ p hκ hconv v hv
  filter_upwards [hslice n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      (η / 2) (half_pos hη) z hz κ p hκ hconv,
    htime n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      (η / 2) (half_pos hη) z hz κ p hκ hconv v hv] with m h1 h2
  intro _ _
  have h4 := (abs_sub_abs_le_abs_sub _ _).trans h2
  linarith

end RicciFlow.Bamler.Structure
