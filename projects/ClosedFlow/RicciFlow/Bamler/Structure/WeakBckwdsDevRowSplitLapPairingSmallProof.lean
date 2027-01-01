/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDerivSmallAtRegularSplit

/-! # The splitting pairing at one regular point over the smallness of the Laplacians

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 y∞ = Δy∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31.

`weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_lapSmall` proves the frozen child
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`
(`WeakBckwdsDevRowRadialDerivSmallAtRegularSplit.lean`) over one child,
`WeakBckwdsDevRowSplitLapSmallAtRegularStatement'`: each Laplacian `Δyₖ` alone is small at
`(p m, Tⱼ + v m)`, with no band hypothesis.

The size of `yₖ` is controlled by the band alone (`LimitRow.splitLapPairing_abs_le`): at a slab
time `u ∈ (-3, 0)`, `q ≥ q₁ > 0`, `f ≤ G₁` and the row entropy bound `W ≥ -Y` give
`Σₖ yₖ² < 4(-u)(f - W) ≤ 12 max(G₁ + Y, 0)`, so `|Σₖ yₖ Δyₖ| ≤ (n - 2) √B · max |Δyₖ|`.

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

/-! ## The band bounds the splitting pairing by the Laplacians -/

/-- A sum of products with factors bounded by `A` and `η'` is bounded by `k A η'`. -/
theorem abs_sum_mul_le_of_bounds {k : ℕ} (a b : Fin k → ℝ) {A η' : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ η') :
    |∑ i, a i * b i| ≤ (k : ℝ) * (A * η') := by
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, A * η' := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
    _ = (k : ℝ) * (A * η') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

namespace LimitRow

variable {Y : ℝ}

/-- **The band bounds the splitting coordinates.** At a slab time `u ∈ (-3, 0)`, if
`q(x, T + u) ≥ q₁ > 0` and `f(x, T + u) ≤ G₁`, then `yᵢ(x, T + u)² ≤ 12 max(G₁ + Y, 0)`:
`Σ yᵢ² ≤ 4(-u)(f - W) - q₁` and `W = 𝒩_{p,T}(1) ≥ -Y`. -/
theorem sq_le_of_band (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (x : Z.M)
    {u q₁ G₁ : ℝ} (hu : u ∈ Ioo (-3 : ℝ) 0) (hq₁ : 0 < q₁)
    (hq : q₁ ≤ Z.radial y (Z.T + u) x)
    (hf : kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x ≤ G₁) (i : Fin k) :
    y i (Z.T + u) x ^ 2 ≤ 12 * max (G₁ + Y) 0 := by
  have hW := Z.entropy
  unfold radial at hq
  have e : Z.T - (Z.T + u) = -u := by ring
  rw [e] at hq
  have hsum : y i (Z.T + u) x ^ 2 ≤ ∑ j, y j (Z.T + u) x ^ 2 :=
    Finset.single_le_sum (f := fun j => y j (Z.T + u) x ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hτ : 0 < -u := neg_pos.mpr hu.2
  have hτ3 : -u < 3 := by linarith [hu.1]
  have hfw : kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x -
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p ≤ max (G₁ + Y) 0 :=
    (by linarith : _ ≤ G₁ + Y).trans (le_max_left _ _)
  have hm : 0 ≤ max (G₁ + Y) 0 := le_max_right _ _
  have h4 : 4 * -u * (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x -
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p) ≤ 12 * max (G₁ + Y) 0 := by
    calc _ ≤ 4 * -u * max (G₁ + Y) 0 := by gcongr
      _ ≤ 4 * 3 * max (G₁ + Y) 0 := by gcongr
      _ = 12 * max (G₁ + Y) 0 := by ring
  linarith

/-- **The band bounds the splitting pairing by the Laplacians.** At a slab time `u ∈ (-3, 0)`,
under the band `q ≥ q₁ > 0`, `f ≤ G₁`, if every `|Δyᵢ| ≤ η / (k √B + 1)` with
`B = 12 max(G₁ + Y, 0)`, then `|Σᵢ yᵢ Δyᵢ| ≤ η`. -/
theorem splitLapPairing_abs_le (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ)
    (x : Z.M) {u q₁ G₁ η : ℝ} (hu : u ∈ Ioo (-3 : ℝ) 0) (hq₁ : 0 < q₁)
    (hq : q₁ ≤ Z.radial y (Z.T + u) x)
    (hf : kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x ≤ G₁) (hη : 0 < η)
    (hl : ∀ i, |sliceLaplacian Z.S.base.metric (Z.T + u) (y i (Z.T + u)) x| ≤
      η / ((k : ℝ) * Real.sqrt (12 * max (G₁ + Y) 0) + 1)) :
    |Z.splitLapPairing y x u| ≤ η := by
  set A := Real.sqrt (12 * max (G₁ + Y) 0) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hy : ∀ i, |y i (Z.T + u) x| ≤ A := fun i =>
    Real.abs_le_sqrt (Z.sq_le_of_band y x hu hq₁ hq hf i)
  have hden : 0 < (k : ℝ) * A + 1 := by positivity
  have hb := abs_sum_mul_le_of_bounds _ _ hy hl
  unfold splitLapPairing
  refine hb.trans ?_
  have he : (k : ℝ) * A * (η / ((k : ℝ) * A + 1)) ≤ ((k : ℝ) * A + 1) * (η / ((k : ℝ) * A + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_pos hη hden).le
  rw [mul_div_cancel₀ _ hden.ne'] at he
  calc (k : ℝ) * (A * (η / ((k : ℝ) * A + 1))) = (k : ℝ) * A * (η / ((k : ℝ) * A + 1)) := by
        ring
    _ ≤ η := he

end LimitRow

/-! ## The child: each Laplacian is small at one regular point -/

variable (E) in
/-- **Each splitting Laplacian is small at families converging to one regular point** (Bamler III,
l.5753 at the row level: `Δy∞ = ∂_𝔱 y∞ = 0`; Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`, without the band: for every `η > 0`
and every component `a`, eventually in `m`, `|Δ_{g(Tⱼ + v m)} yⱼ,ₐ(Tⱼ + v m)|(p m) ≤ η`.

*Why true (route).* `Δyⱼ,ₐ = ∂_t yⱼ,ₐ` (`WeakBckwdsRowHyps.heat`). On a regular chart `c` about
`z` at the slice `t(z)`, `limitFromStrongSplitting` (with `splitSlice`, `splitRow_split` and the
engine `limitRowSliceEngine`) gives, along a further subsequence, a limit with zero Hessian and
`|∂_t yⱼ,ₐ(T + t(z))| → 0` uniformly on chart images of compacts; the `σ`-window of
`SliceConvergence.chart_spacetime_data` bounds `∂²_t yⱼ,ₐ` uniformly there, so the bound moves
to the slab times `v m → t(z)`. The points `p m` lie eventually in the chart image of a compact
neighbourhood of `z` (Theorem 9.31 (c); the capture of `limitRowSpacetimeMapsSliceCaptureVarying`),
and the sub-subsequence principle (`eventually_of_forall_strictMono_subseq`) removes the
subsequence. All `z`-dependent constants enter only the eventual index.

*Refute verdict.* Survives. Static flat rows with linear `yₖ`: `Δyₖ = 0`. Static flat cone rows
off the axis: `yₖ` are the linear `ℝⁿ⁻²` coordinates. No `y` bound is needed: only `Δyₖ` is
read. -/
def WeakBckwdsDevRowSplitLapSmallAtRegularStatement' : Prop :=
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
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)) (p m)| ≤ η

/-! ## The assembly -/

/-- **The splitting pairing at one regular point over the smallness of the Laplacians.** The
child at `η / ((n - 2) √B + 1)`, `B = 12 max(G₁ + Y, 0)`, for every component (finitely many),
with `v m ∈ (-3, 0)` eventually, and `LimitRow.splitLapPairing_abs_le` under the band. -/
theorem weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_lapSmall
    (hlap : WeakBckwdsDevRowSplitLapSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ η
    hq₁ hη z hz κ p hκ hconv v hv
  have hden : 0 < ((n - 2 : ℕ) : ℝ) * Real.sqrt (12 * max (G₁ + Y) 0) + 1 := by positivity
  have hη' : 0 < η / (((n - 2 : ℕ) : ℝ) * Real.sqrt (12 * max (G₁ + Y) 0) + 1) :=
    div_pos hη hden
  have hvI : ∀ᶠ m in atTop, v m ∈ Ioo (-3 : ℝ) 0 :=
    hv.eventually (Ioo_mem_nhds (by linarith [hz.1]) hz.2)
  filter_upwards [eventually_all.2 fun a => hlap n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C
      hlim M hlt hS hI hIn hcompat _ hη' z hz κ p hκ hconv v hv a, hvI] with m hl hvm
  intro hq hf
  exact (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).splitLapPairing_abs_le _ (p m) hvm hq₁ hq
    hf hη hl

/-- **The time derivatives are small at one regular point over the kernel defect child and the
Laplacian child.** -/
theorem weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defect_lapSmall
    (hker : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hlap : WeakBckwdsDevRowSplitLapSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'.{u} E :=
  weakBckwdsDevRowRadialDerivSmallAtRegular'_of_defects hker
    (weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_lapSmall hlap)

end RicciFlow.Bamler.Structure
