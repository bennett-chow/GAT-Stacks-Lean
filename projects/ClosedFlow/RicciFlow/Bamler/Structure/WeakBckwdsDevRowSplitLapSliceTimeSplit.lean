/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSplitLapPairingSmallProof

/-! # The splitting Laplacians at one regular point over a slice child and a time child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 y∞ = Δy∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31.

`weakBckwdsDevRowSplitLapSmallAtRegular'_of_sliceTime` proves
`WeakBckwdsDevRowSplitLapSmallAtRegularStatement'`
(`WeakBckwdsDevRowSplitLapPairingSmallProof.lean`) over two children, splitting
`Δyₐ(p m, Tⱼ + v m)` at the slice `Tⱼ + t(z)` where the points `p m` converge:

* `WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'` (slice): `∂_t yₐ(p m, Tⱼ + t(z))` is
  small, the format of the time-derivative clause of `limitFromStrongSplitting`;
* `WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'` (time): the Laplacians at
  `Tⱼ + v m` and at `Tⱼ + t(z)` are close at `p m`, for `v m → t(z)`.

At `Tⱼ + t(z)` the time derivative is the Laplacian (`weakBckwdsDevRowSplit_deriv_eq`, from
`WeakBckwdsRowHyps.heat` in the interior of the slab, eventually). Each child is used at `η / 2`.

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

/-- **The time derivative of a splitting component is its Laplacian at slab times in
`(-3, 0)`, eventually along the slab rows** (`WeakBckwdsRowHyps.heat`, once `Dⱼ ≥ 3`). -/
theorem weakBckwdsDevRowSplit_deriv_eq {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) :
    ∀ᶠ j in atTop, ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (a : Fin (n - 2)) (s : ℝ),
      s ∈ Ioo (-3 : ℝ) 0 →
      deriv (fun w => y (L.subsequence (ξ j)) a w x)
          ((weakBckwdsDevSlabRows h L hξ hD j).T + s) =
        sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD j).T + s)
          (y (L.subsequence (ξ j)) a ((weakBckwdsDevSlabRows h L hξ hD j).T + s)) x := by
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [(h.window_tendsto.comp hσ).eventually_ge_atTop 3] with j hj x a s hs
  have hj' : (3 : ℝ) ≤ D (L.subsequence (ξ j)) := hj
  exact ((h.heat (L.subsequence (ξ j)) a ((X (L.subsequence (ξ j))).time + s)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).hasDerivAt
    (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))).deriv

/-! ## The two children -/

variable (E) in
/-- **The time derivative of each splitting component is small at the slice of a regular point**
(Bamler III, l.5753 at the row level; Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowSplitLapSmallAtRegularStatement'`, for every `η > 0` and every component `a`,
eventually in `m`, `|∂_t yⱼ,ₐ(p m, Tⱼ + t(z))| ≤ η`, at the slice `t(z)` at which the points
`p m` converge to `z`.

*Why true (route).* For a regular chart `c` of `R` about `z` with `t(z) ∈ interior c.times`,
`limitRowSliceEngine` gives a `SliceConvergence` at `t(z)`, transferred by `splitSlice` to the
split rows with `splitRow_split`; along every subsequence, `limitFromStrongSplitting` gives a
further subsequence on which `|∂_t yⱼ,ₐ(T + t(z))| → 0` uniformly on chart images of compacts.
The points `p m`, converging within `C` to `z` at the slice `t(z)`, lie eventually in the chart
image of a compact neighbourhood of the chart point of `z` (Theorem 9.31 (c); the capture
`limitRowSpacetimeMapsSliceCaptureVarying` at constant times). The sub-subsequence principle
(`eventually_of_forall_strictMono_subseq`) removes the subsequence. The chart image must be
captured before reading `L.chart` off its domain.

*Refute verdict.* Survives. Static flat rows with linear `yₖ`: `∂_t yₖ = 0`. Static flat cone
rows: at a regular point (off the axis) the `yₖ` are the linear `ℝⁿ⁻²` coordinates. -/
def WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement' : Prop :=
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
    ∀ a : Fin (n - 2), ∀ᶠ m in atTop,
      |deriv (fun w => y (L.subsequence (ξ (φ (κ m)))) a w (p m))
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + ((z : R.flow.SpaceTime).time : ℝ))| ≤
        η

variable (E) in
/-- **The splitting Laplacians at one regular point move little in time** (Bamler II
Theorem 9.31, through the `σ`-window). In the setting of
`WeakBckwdsDevRowSplitLapSmallAtRegularStatement'`, for slab times `v m → t(z)`, every `η > 0`
and every component `a`, eventually in `m`, the Laplacians of `yⱼ,ₐ` at `(p m, Tⱼ + v m)` and at
`(p m, Tⱼ + t(z))` differ by at most `η`.

*Why true (route).* `Δyⱼ,ₐ = ∂_t yⱼ,ₐ`, so the difference is `∫ ∂²_t yⱼ,ₐ(p m, ·)` over the
interval between `Tⱼ + t(z)` and `Tⱼ + v m`. `SliceConvergence.chart_spacetime_data` (with
`splitSlice`, `splitRow_split`) makes `(σ, w) ↦ yⱼ,ₐ(Tⱼ + t(z) + σ, L.chart (c.symm w))` uniformly
smooth on `(-ρ, ρ) × U`, so `|∂²_t yⱼ,ₐ| ≤ A` there, uniformly in `j` (eventually); the point
`p m` is captured in the chart image of a compact subset of `U` at the slice `t(z)` (as for the
slice child) and stays a fixed row point while `σ` moves. Hence the difference is
`≤ A |v m - t(z)| → 0`. `ρ` and `A` depend on `z` and enter only the eventual index.

*Refute verdict.* Survives. Static rows with time-independent `yₖ`: the difference is `0`. A
row point that is captured at the slice `t(z)` keeps its chart coordinates for `σ ∈ (-ρ, ρ)`
because the window charts are the slice charts `L.chart i ∘ c.symm` at every `σ`. -/
def WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement' : Prop :=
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
    ∀ a : Fin (n - 2), ∀ᶠ m in atTop,
      |sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
          (y (L.subsequence (ξ (φ (κ m)))) a
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)) (p m) -
        sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + ((z : R.flow.SpaceTime).time : ℝ))
          (y (L.subsequence (ξ (φ (κ m)))) a
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + ((z : R.flow.SpaceTime).time : ℝ)))
          (p m)| ≤ η

/-! ## The assembly -/

/-- **The splitting Laplacians at one regular point over the slice child and the time child**,
each at `η / 2`, with `∂_t yₐ = Δyₐ` at `Tⱼ + t(z)`, `t(z) ∈ [-2, 0)`, eventually. -/
theorem weakBckwdsDevRowSplitLapSmallAtRegular'_of_sliceTime
    (hslice : WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'.{u} E)
    (htime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowSplitLapSmallAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ p
    hκ hconv v hv a
  have hzI : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 : ℝ) 0 :=
    ⟨by linarith [hz.1], hz.2⟩
  filter_upwards [hslice n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      (η / 2) (half_pos hη) z hz κ p hκ hconv a,
    htime n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      (η / 2) (half_pos hη) z hz κ p hκ hconv v hv a,
    (hlim.1.comp hκ).tendsto_atTop.eventually (weakBckwdsDevRowSplit_deriv_eq h L hξ hD)]
    with m h1 h2 h3
  simp only [Function.comp_apply] at h1 h2 h3 ⊢
  rw [h3 (p m) a _ hzI] at h1
  have h4 := (abs_sub_abs_le_abs_sub _ _).trans h2
  linarith

/-- **The splitting pairing at one regular point over the slice child and the time child.** -/
theorem weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_sliceTime
    (hslice : WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'.{u} E)
    (htime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E :=
  weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_lapSmall
    (weakBckwdsDevRowSplitLapSmallAtRegular'_of_sliceTime hslice htime)

end RicciFlow.Bamler.Structure
