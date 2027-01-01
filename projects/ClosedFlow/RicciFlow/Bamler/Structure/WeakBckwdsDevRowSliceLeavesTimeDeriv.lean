/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSplitLapSliceTimeSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFlatLimitChartsProof

/-! # The splitting time derivative at the slice of a regular point over a capture child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 y∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31 (c).

* `WeakBckwdsDevRowSliceChartCaptureStatement'` (open child, the shared capture gap): along a
  further subsequence of every subsequence, the slab rows converge smoothly at the slice `t(z)`
  (a `SliceConvergence` along `φ ∘ κ ∘ μ ∘ ν`) and the points `p` are eventually chart images of
  points of one compact set.
* `weakBckwdsDevRowSplitTimeDerivSmallAtSlice'_of_capture` (proved over the capture child):
  the frozen child `WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'`, by the time-derivative
  clause of `limitFromStrongSplitting` on the split rows (`splitSlice`, `splitRow_split`) and the
  sub-subsequence principle `eventually_of_forall_strictMono_subseq`.

The capture child carries its own `SliceConvergence`: capture for an arbitrary
`SliceConvergence` would be false (its charts are not tied to the correspondence `C`), so the
slice convergence and the capture are produced together.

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

variable (E) in
/-- **Capture of converging row points in a slice chart** (Bamler II Theorem 9.31 (c), at the
slice of a regular point). In the setting of
`WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'`: for every subsequence `μ` there are a
further subsequence `ν`, a smooth limit `(N, g)` of dimension `dim E`, a `SliceConvergence` of the
slab rows at the slice `t(z)` along `φ ∘ κ ∘ μ ∘ ν`, and a compact `Q ⊆ N` such that eventually
`p (μ (ν i))` is the chart image of a point of `Q`.

*Why true (route).* `z` is regular and `t(z) < 0`; a regular chart `c` around `z` has `t(z)` in
the interior of its times (`mem_interior_times_of_regularPart`; capture fails at a chart's top
time). `limitRowSliceEngine` gives a `SliceConvergence` on `c.Carrier` built from `C`, along
`φ`, restricted here to `κ ∘ μ ∘ ν`. Since `(p m, t(z)) → z` within `C`, the points land in the
chart image of a compact neighbourhood of the chart point of `z` (`point_tendsto`,
`limitRowFloorPointsCloseVarying`, `limitRowSpacetimeMapsSliceCaptureVarying` at constant times).
This is the gap owned in `LimitRowSliceChartCaptureAtRegular.lean`.

*Refute check.* Static flat rows (`ℝⁿ`, Gaussian pole): the charts are the identity up to
isometries determined by `C`, and converging points stay in a compact ball. Capture for an
arbitrary `SliceConvergence` (not built from `C`) can fail; this statement produces its own. -/
def WeakBckwdsDevRowSliceChartCaptureStatement' : Prop :=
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
    ∀ μ : ℕ → ℕ, StrictMono μ → ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ (d : ℕ) (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N) (_ : IsManifold (𝓡 d) ∞ N)
        (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 d) N),
        d = Module.finrank ℝ E ∧
        ∃ Lc : SliceConvergence (weakBckwdsDevSlabRows h L hξ hD) (fun i => φ (κ (μ (ν i))))
            ((z : R.flow.SpaceTime).time : ℝ) g,
          ∃ Q : Set N, IsCompact Q ∧ ∀ᶠ i in atTop, ∃ w ∈ Q, p (μ (ν i)) = Lc.chart i w

/-- **The splitting time derivative at the slice of a regular point over the capture child**:
the time-derivative clause of `limitFromStrongSplitting` on the split rows, at the captured
points, and the sub-subsequence principle. -/
theorem weakBckwdsDevRowSplitTimeDerivSmallAtSlice'_of_capture
    (hcap : WeakBckwdsDevRowSliceChartCaptureStatement'.{u} E) :
    WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ
    p hκ hconv a
  refine eventually_of_forall_strictMono_subseq (fun μ hμ => ?_)
  obtain ⟨ν, hν, d, N, _, _, _, _, _, g, hd, Lc, Q, hQ, hc⟩ :=
    hcap n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
      hconv μ hμ
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
  set h' := h.comp (L.strictMono.comp hξ).tendsto_atTop with hh'
  obtain ⟨ψ', hψ', -, -, -, -, hder⟩ := limitFromStrongSplitting (E := E) (k := n - 2)
    (by omega) Y (h'.splitRow hD) (fun i => y (L.subsequence (ξ i)))
    (h'.splitRow_tolerance_tendsto hD) (h'.splitRow_split hD) (fun i => φ (κ (μ (ν i))))
    (hlim.1.comp (hκ.comp (hμ.comp hν))) ((z : R.flow.SpaceTime).time : ℝ) hz.2 d N g hd
    (h'.splitSlice Lc)
  refine ⟨ν ∘ ψ', hν.comp hψ', ?_⟩
  filter_upwards [hder a Q hQ η hη, hψ'.tendsto_atTop.eventually hc] with i h1 h2
  obtain ⟨w, hw, hpw⟩ := h2
  have h3 := h1 w hw
  simp only [Function.comp_apply]
  rw [hpw]
  exact h3

end RicciFlow.Bamler.Structure
