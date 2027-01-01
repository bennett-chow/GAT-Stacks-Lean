/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceLeavesDefect
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityAveraging
import RicciFlow.Geometry.Metric.ExplicitPathLength

/-! # A row quantity is small at the slice of a regular point over three local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31.

The generic statement `WeakBckwdsDevRowSliceQuantitySmallStatement' Q` is not true for every
`Q` (for `Q ≡ 1` it fails at `η = 1/2` whenever its setting is inhabited); it holds for the three
limit-identity defects because each is integrally small, locally Lipschitz near a regular point,
and is weighted by a conjugate heat kernel with a floor there. This file proves the reduction
`weakBckwdsDevRowSliceQuantitySmall'_of_local` for every `Q` over three children, in the exact
setting of the frozen statement, at `t = t(z)`, `Z = rows (φ (κ m))`, `g = g_Z`, `T = T_Z`,
`ν_σ = ν_{p_Z, T; T + σ}` and `B_σ(ρ) = {x : d_{g(T + σ)}(p m, x) < ρ}`:

* `WeakBckwdsDevRowSliceQuantityLocalLipStatement' Q` (local Lipschitz, open): there are
  `A ≥ 0`, `ρ₀ > 0` such that for `ρ ∈ (0, ρ₀]`, eventually,
  `|Q(p m, t) - Q(x, σ)| ≤ A ρ` for `σ ∈ [t - ρ, t]` and `x ∈ B_σ(ρ)`;
* `WeakBckwdsDevRowSliceKernelMassFloorStatement'` (kernel mass floor, open, `Q`-free): there is
  `ρ₀ > 0` such that for `ρ ∈ (0, ρ₀]` there is `c > 0` with, eventually,
  `ν_σ(B_σ(ρ)) ≥ c` for `σ ∈ [t - ρ, t]`;
* `WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement' Q` (window `L¹` smallness, open): there
  is `ρ₁ > 0` with `∫_{t - ρ₁}^{t} ∫ |Q(·, σ)| dν_σ dσ → 0`.

The proof is the averaging principle `abs_le_of_window_lintegral_le`: if `|Q(p m, t)| > η`, then
`|Q| ≥ η/2` on the parabolic set `⋃_{σ ∈ [t - ρ, t]} {σ} × B_σ(ρ)` for `A ρ ≤ η/2`, whose
`dν dσ`-mass is at least `c ρ`, against window smallness at `δ = ρ c η / 4`.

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
open DifferentialGeometry.PDE.RicciFlow.Entropy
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

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

namespace LimitRow

variable {Y : ℝ}

/-- The time-`(T + σ)` ball `{y : d_{g(T + σ)}(x, y) < ρ}` of a limit row. -/
def sliceBall (Z : LimitRow.{u} E Y) (x : Z.M) (σ ρ : ℝ) : Set Z.M :=
  {y | riemannianEDistOf (Z.S.base.metric (Z.T + σ)) x y < ENNReal.ofReal ρ}

/-- The conjugate heat kernel measure `ν_{p, T; T + σ}` of the pole of a limit row. -/
def sliceKernelMeasure (Z : LimitRow.{u} E Y) (σ : ℝ) : Measure Z.M :=
  conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + σ)

/-- Slice balls are open, hence measurable. -/
theorem measurableSet_sliceBall (Z : LimitRow.{u} E Y) (x : Z.M) (σ ρ : ℝ) :
    MeasurableSet (Z.sliceBall x σ ρ) :=
  (isOpen_lt (continuous_riemannianEDistOf _ _) continuous_const).measurableSet

end LimitRow

variable (E) in
/-- **Child: a local Lipschitz bound for a row quantity near the slice of a regular point.**
In the setting of `WeakBckwdsDevRowSliceQuantitySmallStatement'`: there are `A ≥ 0` and
`ρ₀ > 0` such that for every `ρ ∈ (0, ρ₀]`, eventually in `m`, for every slab time
`σ ∈ [t(z) - ρ, t(z)]` and every `x` with `d_{g(T + σ)}(p m, x) < ρ`,
`|Q(p m, t(z)) - Q(x, σ)| ≤ A ρ`.

*Why true (for the three defects).* `z ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`); on a compact backward
parabolic neighbourhood of `z` in `ℛ` the rows converge smoothly (Bamler II Theorem 9.31), so the
curvature, the pole kernel (with a positive floor, hence `f = -log K - (n/2) log(4πτ)`) and their
derivatives are uniformly bounded there; `τR`, `τ(R + Δf) - n/2` and `w - W` (`W ∈ [-Y, 0]`) are
then uniformly `C¹` in space-time near the captured points `p m`, and for `ρ₀` small the
parabolic ball lies in that neighbourhood. The same input as
`WeakBckwdsDevRowRadialLocalC1Statement'`, for these three quantities.

*Refute check.* Static flat rows (Gaussian pole): all three defects vanish identically. -/
def WeakBckwdsDevRowSliceQuantityLocalLipStatement'
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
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
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∀ᶠ m in atTop,
      ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ) ((z : R.flow.SpaceTime).time : ℝ),
        ∀ x ∈ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBall (p m) σ ρ,
          |Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) (p m) ((z : R.flow.SpaceTime).time : ℝ) -
            Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) x σ| ≤ A * ρ

variable (E) in
/-- **Child: a conjugate kernel mass floor on small balls near the slice of a regular point.**
In the setting of `WeakBckwdsDevRowSliceQuantitySmallStatement'`: there is `ρ₀ > 0` such that for
every `ρ ∈ (0, ρ₀]` there is `c > 0` with, eventually in `m`, for every `σ ∈ [t(z) - ρ, t(z)]`,
`ν_{p, T; T + σ}({x : d_{g(T + σ)}(p m, x) < ρ}) ≥ c`.

*Why true (route).* `t(z) < 0`, so `T + σ < T` and `ν` has the density `K(p, T; ·, T + σ)`. Near
the regular `z` the pole kernels converge locally smoothly to a positive limit kernel (Bamler II
Theorem 9.31), giving a floor `K ≥ c₀ > 0` on a backward parabolic neighbourhood; the curvature
is bounded there, so `vol_{g(T + σ)}(B(p m, ρ)) ≥ c₁ ρⁿ` for `ρ ≤ ρ₀`. Take `c = c₀ c₁ ρⁿ`.

*Refute check.* Flat Gaussian rows: `ν = (4πτ)^{-n/2} e^{-|x|²/(4τ)} dx`, `τ ∈ [-t, 2 - t]`
bounded away from `0` and `∞`, and `p m` stays bounded: the floor holds. -/
def WeakBckwdsDevRowSliceKernelMassFloorStatement' : Prop :=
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
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop,
      ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ) ((z : R.flow.SpaceTime).time : ℝ),
        ENNReal.ofReal c ≤
          (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBall (p m) σ ρ)

variable (E) in
/-- **Child: window `L¹` smallness of a row quantity before the slice of a regular point.**
In the setting of `WeakBckwdsDevRowSliceQuantitySmallStatement'`: there is `ρ₁ > 0` such that
`∫_{t(z) - ρ₁}^{t(z)} ∫ |Q(x, σ)| dν_{p, T; T + σ}(x) dσ → 0` along `m`.

*Why true (for the three defects).* For `ρ₁ ≤ 1`, the window `[T + t(z) - ρ₁, T + t(z)]`
lies eventually in the band `[T - εⱼ⁻¹, T - εⱼ]`. Scalar: `R ≥ -εⱼ` and `∫ R dν ≤ εⱼ`
(`IsScaleNormalizedAlmostStatic`) give `∫ |R| dν ≤ 3 εⱼ` on each slice, and `τ ≤ 3`.
Bracket: `selfsimilarScalarError` (anchor `𝒩(T - 1)`) is `≤ εⱼ` on each slice. Trace:
`|τ(R + Δf) - n/2|² ≤ n τ · τ|Ric + ∇²f - g/(2τ)|²`, so the `L²` norm over the window is
`≤ 3n · selfsimilarTensorError ≤ 3n εⱼ`, and Cauchy-Schwarz against the probability measures.

*Refute check.* Static flat rows (Gaussian pole): all three defects vanish identically. -/
def WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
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
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
      ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ₁) ((z : R.flow.SpaceTime).time : ℝ),
          ∫⁻ x, ENNReal.ofReal |Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) x σ|
            ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ENNReal.ofReal δ

/-- **A row quantity is small at the slice of a regular point over the three local children**
(the averaging principle `abs_le_of_window_lintegral_le`). -/
theorem weakBckwdsDevRowSliceQuantitySmall'_of_local
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (hlip : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E Q)
    (hmass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hl1 : WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E Q) :
    WeakBckwdsDevRowSliceQuantitySmallStatement'.{u} E Q := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ
    p hκ hconv
  obtain ⟨A, ρ₀, hA, hρ₀, hL⟩ := hlip n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨ρ₀', hρ₀', hM⟩ := hmass n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨ρ₁, hρ₁, hI1⟩ := hl1 n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  set ρ : ℝ := min (min ρ₀ ρ₀') (min ρ₁ (η / (2 * (A + 1)))) with hρdef
  have hA1 : 0 < 2 * (A + 1) := by positivity
  have hρpos : 0 < ρ := lt_min (lt_min hρ₀ hρ₀') (lt_min hρ₁ (div_pos hη hA1))
  have hρ0 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ0' : ρ ≤ ρ₀' := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η / (2 * (A + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hAρ : A * ρ ≤ η / 2 := by
    have h1 : ρ * (2 * (A + 1)) ≤ η := (le_div_iff₀ hA1).1 hρη
    nlinarith
  obtain ⟨c, hc, hMc⟩ := hM ρ ⟨hρpos, hρ0'⟩
  have hδ : 0 < ρ * c * η / 4 := by positivity
  filter_upwards [hL ρ ⟨hρpos, hρ0⟩, hMc, hI1 _ hδ] with m h1 h2 h3
  let _ : MeasurableSpace (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M := borel _
  refine abs_le_of_window_lintegral_le (α := (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M)
    (fun σ => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ) measurableSet_Icc
    (fun σ => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBall (p m) σ ρ)
    (fun σ _ => LimitRow.measurableSet_sliceBall _ _ _ _)
    (fun σ x => Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) x σ) (a := A * ρ) (η := η)
    (δ := ρ * c * η / 4) (c := c) (ℓ := ρ)
    hc.le hρpos.le hδ.le h1 h2 ?_ ?_ ?_
  · simp only [Real.volume_Icc, sub_sub_cancel]
  · refine le_trans (lintegral_mono_set ?_) h3
    exact Icc_subset_Icc (by linarith) le_rfl
  · have hηA : η / 2 ≤ η - A * ρ := by linarith
    have hcρ : 0 < c * ρ := mul_pos hc hρpos
    have : η / 2 * (c * ρ) ≤ (η - A * ρ) * (c * ρ) := mul_le_mul_of_nonneg_right hηA hcρ.le
    nlinarith

/-! ## The three limit-identity leaves over their local children -/

/-- **The scalar leaf `τR → 0` over its local children.** -/
theorem weakBckwdsDevRowSliceScalarSmall'_of_local
    (hlip : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hmass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hl1 : WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s)) :
    WeakBckwdsDevRowSliceScalarSmallStatement'.{u} E :=
  weakBckwdsDevRowSliceQuantitySmall'_of_local _ hlip hmass hl1

/-- **The trace leaf `τ(R + Δf) - n/2 → 0` over its local children.** -/
theorem weakBckwdsDevRowSliceTraceSmall'_of_local
    (hlip : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hmass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hl1 : WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s)) :
    WeakBckwdsDevRowSliceTraceSmallStatement'.{u} E :=
  weakBckwdsDevRowSliceQuantitySmall'_of_local _ hlip hmass hl1

/-- **The bracket leaf `w - W → 0` over its local children.** -/
theorem weakBckwdsDevRowSliceBracketSmall'_of_local
    (hlip : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hmass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hl1 : WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s)) :
    WeakBckwdsDevRowSliceBracketSmallStatement'.{u} E :=
  weakBckwdsDevRowSliceQuantitySmall'_of_local _ hlip hmass hl1

end RicciFlow.Bamler.Structure
