/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorLimit
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # (γ) Positivity of the limit kernel, split and filled

Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`: `Prop_compare_CHF`(a) and
`Prop_supp_XX` (l.1194, supports of conjugate heat flows), Theorem 9.12(f) (`K > 0` on `ℛ`,
proof l.5106–5131); Bamler III, arXiv:2009.03243v2, line 7131.

The frozen `CentredLimitBaseKernelPositiveStatement` (`CentredBaseKernelFloorLimit.lean`) is
closed here, sorry-free, by `centredLimitBaseKernelPositive_of_children` over two named children,
both proved in this file.

* (γ1) **Full support at the limit level** (`LimitPairKernelFullSupportStatement`, proved by
  `limitPairKernelFullSupport`): for every metric flow pair `R`, every point `x` and every time
  `s < 𝔱(x)`, `supp ν_{x;s} = R_s`. Producer: `Prop_supp_XX` in the form
  `Bamler.MetricFlow.sliceSupport_eq_kernel_support` and
  `Bamler.MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport` (`MetricFlow/Support.lean`,
  from Gaussian regularization), plus the pair field `MetricFlowPair.fullSupport`. So full
  support holds for every basepoint, not only for the pair's own measure.
* (γ2) **Strong maximum principle at chart points of the limit**
  (`CentredLimitChartKernelPositiveStatement`, proved by `centredLimitChartKernelPositive`):
  every chart point `c'(y', t)`, `t < -1/2`, is a regular point and the regular-part heat kernel
  `K(x∞; c'(y', t))` is positive. Producers: `limitRowChartTimesNhd` (chart times below `0` are
  relatively open in a limit-row slab limit, from `H`-concentration, full support and the natural
  topology) and `Bamler.MetricFlow.regularPartHeatKernel_pos_iff_mem_sliceSupport`, whose proof
  is the limit-level strong maximum principle `RegularChart.exists_isOpen_kernel_image_eq_zero`
  (`MetricFlow/RegularPartHeatKernelPositive.lean`, through
  `BackwardPositivity.conjugateHeat_zero_on_of_zero`), fed by (γ1).
* (glue) A continuous chart density equals `K` everywhere on the chart
  (`Bamler.MetricFlow.eq_regularPartHeatKernel_of_comap_eq_withDensity`), applied to
  `max v 0`, which has the same `ofReal` density and is nonnegative.

## Refute verdict

(γ) is **true as frozen**. Components of `ℛ_t` not charged by `ν_{x∞;t}` do not exist: (γ1)
gives full support for every basepoint (the ghost-sheet obstruction of
`RegularPartHeatKernelPositive.lean` is excluded by the pair field). A chart whose time interval
ends at `t` is excluded by `limitRowChartTimesNhd` (`t < -1/2 < 0`). A "junk" `v` is impossible:
the slice is a measurable embedding, so the density is unique up to null sets, and the chart
volume has full support, so a continuous `v` is determined everywhere; negative values of `v`
are handled by `max v 0`. No row-level route (and so no circularity with the kernel floor) is
used.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (γ1) Full support of every limit kernel -/

/-- **(γ1) Full support of `ν_{x;s}` for every basepoint** (Bamler II `Prop_supp_XX`): on the
flow of a metric flow pair, every backward kernel `ν_{x;s}`, `s < 𝔱(x)`, has full support.

*Producers.* `sliceSupport_eq_kernel_support` and `ConjugateHeatFlow.support_eq_sliceSupport`
(`MetricFlow/Support.lean`) and `MetricFlowPair.fullSupport`.

*Refute.* True for every pair; strictness `s < 𝔱(x)` is needed (at `s = 𝔱(x)` the kernel is a
Dirac mass). -/
def LimitPairKernelFullSupportStatement : Prop :=
  ∀ {I : Set ℝ} (R : MetricFlowPair.{u} I) (x : R.flow.SpaceTime) (s : R.times)
    (hs : s < x.time),
    (R.flow.kernel s x.time hs.le x.point : Measure (R.flow.Slice s)).support = univ

/-- **(γ1), proved.** -/
theorem limitPairKernelFullSupport : LimitPairKernelFullSupportStatement.{u} := by
  intro I R x s hs
  rw [← _root_.Bamler.MetricFlow.sliceSupport_eq_kernel_support R.flow s x.time hs x.point,
    ← _root_.Bamler.MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport R.flow R.conjugate s
      x.time hs]
  exact R.fullSupport s

/-! ## (γ2) The strong maximum principle at chart points -/

/-- **(γ2) Positivity of the regular-part heat kernel at chart points of the limit** (Bamler II
Theorem 9.12(f)). In the setting of `CentredLimitBaseKernelPositiveStatement`, for every regular
chart `c'` of `R`, chart time `t < -1/2` and `y'`, the time `t` is relatively open in `c'`
and `K(x∞; c'(y', t)) > 0`.

*Producers.* `limitRowChartTimesNhd`; the limit-level strong maximum principle
`RegularChart.exists_isOpen_kernel_image_eq_zero` through
`regularPartHeatKernel_pos_iff_mem_sliceSupport`; (γ1).

*Refute.* Not vacuous (static flat rows: Gaussian kernel). `t < -1/2 < 0` keeps `t` below the
singleton top slice, as `limitRowChartTimesNhd` requires. -/
def CentredLimitChartKernelPositiveStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (x : R.flow.SpaceTime) (c' : R.flow.RegularChart) (t : ℝ), t ∈ c'.times →
      t < x.time → t < -1 / 2 → ∀ y' : c'.Carrier,
      ∃ hs : t ∈ c'.openTimes,
        0 < R.flow.regularPartHeatKernel x (c'.toSpaceTime (y', ⟨t, hs.1⟩))

/-- **(γ2), proved.** -/
theorem centredLimitChartKernelPositive :
    CentredLimitChartKernelPositiveStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim x c' t ht htx ht2 y'
  have hR : R.times = Iic 0 := hlim.2.1
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ τ ∈ R.times, ∃ s ∈ R.times, s < τ := by
    intro τ hτ
    refine ⟨τ - 1, ?_, by linarith⟩
    rw [hR] at hτ ⊢
    exact (show τ - 1 ≤ 0 by linarith [show τ ≤ 0 from hτ])
  have hnhd : c'.times ∈ 𝓝[R.times] t :=
    limitRowChartTimesNhd (E := E) Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent)
      φ R C hlim c' t ht (by linarith) ⟨y'⟩
  have hs : t ∈ c'.openTimes := ⟨ht, hnhd⟩
  refine ⟨hs, ?_⟩
  have hy : c'.toSpaceTime (y', ⟨t, hs.1⟩) ∈ R.flow.regularPart :=
    c'.isRegularPoint (y', ⟨t, hs.1⟩) hs.2
  rw [_root_.Bamler.MetricFlow.regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy htx,
    _root_.Bamler.MetricFlow.sliceSupport_eq_kernel_support R.flow _ x.time htx x.point,
    limitPairKernelFullSupport R x _ htx]
  exact mem_univ _

/-! ## Closure -/

/-- **`CentredLimitBaseKernelPositiveStatement` over (γ2).** The continuous chart density `v`
agrees with `K(x∞; ·)` on the chart: apply the uniqueness theorem
`eq_regularPartHeatKernel_of_comap_eq_withDensity` to `max v 0`. -/
theorem centredLimitBaseKernelPositive_of_children
    (hγ2 : CentredLimitChartKernelPositiveStatement.{u} E) :
    CentredLimitBaseKernelPositiveStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ _ c₀ q₀ hq₀ _ _ _
    c' t ht _ ht2 v hv y'
  set x := c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) with hx
  have htx : t < x.time := ht2
  have hR : R.times = Iic 0 := hlim.2.1
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ τ ∈ R.times, ∃ s ∈ R.times, s < τ := by
    intro τ hτ
    refine ⟨τ - 1, ?_, by linarith⟩
    rw [hR] at hτ ⊢
    exact (show τ - 1 ≤ 0 by linarith [show τ ≤ 0 from hτ])
  obtain ⟨hs, hpos⟩ :=
    hγ2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x c' t ht htx ht2 y'
  obtain ⟨hvc, hvμ⟩ := hv
  have hwμ : Measure.comap (c'.slice ⟨t, hs.1⟩)
        (R.flow.kernel ⟨t, c'.times_subset hs.1⟩ x.time htx.le x.point) =
      (riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t)).withDensity
        fun q => ENNReal.ofReal (max (v q) 0) := by
    have hfun : (fun q => ENNReal.ofReal (max (v q) 0)) = fun q => ENNReal.ofReal (v q) :=
      funext fun q => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    rw [hfun]
    exact hvμ
  have heq := _root_.Bamler.MetricFlow.eq_regularPartHeatKernel_of_comap_eq_withDensity hI hIl
    c' x hs htx (hvc.max continuous_const) (fun q => le_max_right _ _) hwμ y'
  rw [← heq] at hpos
  rcases lt_or_ge 0 (v y') with h0 | h0
  · exact h0
  · rw [max_eq_right h0] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- **(γ), proved**: the frozen `CentredLimitBaseKernelPositiveStatement`, with no hypotheses. -/
theorem centredLimitBaseKernelPositive : CentredLimitBaseKernelPositiveStatement.{u} E :=
  centredLimitBaseKernelPositive_of_children centredLimitChartKernelPositive

end RicciFlow.Bamler.Structure
