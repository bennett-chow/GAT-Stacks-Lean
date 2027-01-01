/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalLowerSeq

/-! # (Sp-L-seq′) over a time child and a space child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827);
`eq_q_infty_idenitities` (l.5753, `∂_𝔱 q∞ = 0`); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, Theorem 9.31.

`weakBckwdsDevRowRadialLocalSeq'_of_children` proves `WeakBckwdsDevRowRadialLocalSeqStatement'`
(`WeakBckwdsDevRowRadialLocalLowerSeq.lean`) over two children, splitting
`qⱼ(v m, x m) - qⱼ(t₁, p m)` at `qⱼ(v m, p m)` (`t₁ = Tⱼ + s m`):

* `WeakBckwdsDevRowRadialLocalSeqTimeStatement'` (time): at the family point itself,
  `qⱼ(v m, p m) ≥ qⱼ(t₁, p m) - η` eventually, for times `v m ≤ t₁` with `t₁ - v m → 0`;
* `WeakBckwdsDevRowRadialLocalSeqSpaceStatement'` (space): at the time `v m`,
  `qⱼ(v m, x m) ≥ qⱼ(v m, p m) - η` eventually, for `d_{g(v m)}(p m, x m) → 0`.

Each child is applied at `η / 2`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, a radial mass statement
over all band points nor the all-band b1-i is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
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

variable (E) in
/-- **Child (Sp-L-seq-T′): `qⱼ` at the family point is asymptotically lower semicontinuous
backwards in time.** In the situation of (Sp-L-seq′), for times `v m ≤ t₁ = Tⱼ + s m` with
`t₁ - v m → 0` and every `η > 0`: eventually `qⱼ(v m, p m) ≥ qⱼ(t₁, p m) - η`.

*Why true (route).* Near the regular point `z` the rows converge smoothly (Bamler II
Theorem 9.31), so on `[v m, t₁]` the time derivative `∂_u qⱼ(u, p m)` is bounded uniformly in `m`
(eventually): `∂_u qⱼ = -4τR + 4(τ(R + Δfⱼ) - n/2) - 4wⱼ - 2Σ yⱼ Δyⱼ`
(`WeakBckwdsDevRowRadialDerivIdentity.lean`) is bounded by the uniform `C²` bounds of the kernel
(with its floor) and of `yⱼ` on a compact parabolic neighbourhood of `z` in `ℛ*`, which contains
`(p m, u)` for `u ∈ [v m, t₁]` eventually. The mean value theorem gives
`|qⱼ(v m, p m) - qⱼ(t₁, p m)| ≤ A (t₁ - v m) → 0`. (The Drift′ chain shows the stronger fact that
this derivative is small, `WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`.)

*Refute verdict.* Survives. Static flat cone rows: `qⱼ(·, p)` is constant in time up to `o(1)`.
The family point `p m` is fixed in space while the time moves; a curvature bubble along
`[v m, t₁]` near `p m` would contradict the regularity of `z` (the curvature-radius floor at
`(p m, t₁)`, `limitRowConvergentRadiusFloorAlong`, controls a backward parabolic
neighbourhood). -/
def WeakBckwdsDevRowRadialLocalSeqTimeStatement' : Prop :=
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
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∀ v : ℕ → ℝ,
        (∀ m, v m ≤ (X (L.subsequence (ξ (φ (κ m))))).time + s m) →
        Tendsto (fun m => (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m) atTop (𝓝 0) →
        ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m)))))
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) - η ≤
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) (v m) (p m)

variable (E) in
/-- **Child (Sp-L-seq-X′): `qⱼ` is asymptotically lower semicontinuous in space at the family
points.** In the situation of (Sp-L-seq′), for times `v m ≤ t₁ = Tⱼ + s m` with `t₁ - v m → 0`,
row points `x m` with `d_{g(v m)}(p m, x m) → 0` and every `η > 0`: eventually
`qⱼ(v m, x m) ≥ qⱼ(v m, p m) - η`.

*Why true (route).* On a compact parabolic neighbourhood of `z` in `ℛ*` the metrics `g(u)` are
uniformly equivalent to the chart metrics and `|∇qⱼ|_{g(u)} ≤ A` uniformly (Bamler II
Theorem 9.31, `SliceConvergence.chart_spacetime_data` through the `σ`-window: the kernel with its
floor and `yⱼ` are uniformly `C¹`). The `g(v m)`-ball about `p m` of radius `d_{g(v m)}(p m, x m)`
eventually lies in that neighbourhood, so `|qⱼ(v m, x m) - qⱼ(v m, p m)| ≤ A d → 0`.

*Refute verdict.* Survives. Static flat cone rows: `qⱼ = d(·, axis)² + o(1)` is
`2√q`-Lipschitz on bounded sets. Both points are read at the same time `v m`. -/
def WeakBckwdsDevRowRadialLocalSeqSpaceStatement' : Prop :=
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
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∀ (v : ℕ → ℝ) (x : ∀ m, (X (L.subsequence (ξ (φ (κ m))))).data.M),
        (∀ m, v m ≤ (X (L.subsequence (ξ (φ (κ m))))).time + s m) →
        Tendsto (fun m => (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m) atTop (𝓝 0) →
        (∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
          riemannianEDistOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m))
            (p m) (x m) < ENNReal.ofReal r) →
        ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) (v m) (p m) - η ≤
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) (v m) (x m)

/-- **(Sp-L-seq′) over the time child and the space child**, each at `η / 2`. -/
theorem weakBckwdsDevRowRadialLocalSeq'_of_children
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E) :
    WeakBckwdsDevRowRadialLocalSeqStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt κ s p hκ
    hconv v x hvle hvt hdist η hη
  filter_upwards [hT n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt
      κ s p hκ hconv v hvle hvt (η / 2) (half_pos hη),
    hX n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt
      κ s p hκ hconv v x hvle hvt hdist (η / 2) (half_pos hη)] with m h1 h2
  linarith

/-- **Child (Sp-L′) over the time child and the space child.** -/
theorem weakBckwdsDevRowRadialLocalLower'_of_timeSpace
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E) :
    WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E :=
  weakBckwdsDevRowRadialLocalLower'_of_seq (weakBckwdsDevRowRadialLocalSeq'_of_children hT hX)

end RicciFlow.Bamler.Structure
