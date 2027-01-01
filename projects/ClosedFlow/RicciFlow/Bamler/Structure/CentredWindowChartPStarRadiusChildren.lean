/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowChartCoordSupProof
import RicciFlow.Bamler.Structure.CentredChartFamilyPStarRadiusProof
import RicciFlow.Bamler.Structure.CentredLimitPoleKernelBoundProof

/-! # Child (α) of the window-`a` coordinate sup bound, over one row child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`), the `P*`
neighbourhoods of `subsec_parabo_nbhd` (line 1769); Bamler I, arXiv:2008.07093, Proposition 9.5;
Bamler II, arXiv:2008.09298v2, Theorem 9.31(c).

`centredWindowChartPStarRadius_of_rowBound` proves `CentredWindowChartPStarRadiusStatement`
(`CentredWindowChartCoordSupProof.lean`) over one named child:

* (α2w) `CentredWindowRowPoleKernelBoundStatement` (**open**): the window-`a` form of the proved
  `CentredRowPoleKernelBoundStatement` (window `-1`), with the base time `zᵢ - 1/2 + a`.

The rest is proved here: (α1w) the limit-side bound (as `centredLimitPoleKernelBound`, with the
time floor `centredWindowLimitPole_time_floor` above `a`), and (α3w) the pole shift
`centredPoleShift_window_le` (backward contraction to `zᵢ - 1/2`, then
`centredPoleHalfShift_wasserstein_le`).

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay` or `Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section

universe u uE

section PoleShift

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **A time floor above `a` below a compact set.** If every point of a compact `S` has time
in `(a, 0)`, some `r ∈ (a, 0)` is strictly below every time of `S`. -/
theorem centredWindowLimitPole_time_floor {I : Set ℝ} (F : Bamler.MetricFlow.{u} I) {a : ℝ}
    (ha : a < 0) (S : Set F.SpaceTime) (hS : IsCompact S)
    (hSt : ∀ x ∈ S, a < (x.time : ℝ) ∧ (x.time : ℝ) < 0) :
    ∃ r : ℝ, a < r ∧ r < 0 ∧ ∀ x ∈ S, r < (x.time : ℝ) := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨a / 2, by linarith, by linarith, by simp [hE]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne F.continuous_time.continuousOn
    obtain ⟨h1, h2⟩ := hSt x₀ hx₀
    refine ⟨((x₀.time : ℝ) + a) / 2, by linarith, by linarith, fun x hx => ?_⟩
    have h3 : (x₀.time : ℝ) ≤ x.time := isMinOn_iff.1 hmin x hx
    linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(α3w), proved: the pole shift at an earlier base time.** As
`centredPoleHalfShift_wasserstein_le`, at any base time `s ∈ [T - δ⁻¹, T - 1/2]`: the backward
`W₁` contraction from `T - 1/2` down to `s` and the bound there. -/
theorem centredPoleShift_window_le [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) :
    ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (T δ : ℝ), 0 < δ →
      δ ≤ 1 / 100 → Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular →
      X.kernelStart ≤ splittingStart T δ 1 → T + 100 ≤ X.time →
      ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
      ∀ s : ℝ, splittingStart T δ 1 ≤ s → s ≤ T - 1 / 2 →
      ∀ (has : X.kernelStart ≤ s) (h₁ : s ≤ T) (h₂ : T ≤ X.time) (h₃ : s ≤ T + 1 / 2)
        (h₄ : T + 1 / 2 ≤ X.time),
      (riemannianWassersteinOne (X.data.S.base.metric s)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₁ h₂ p)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has h₃ h₄
          p)).toReal ≤ C₀ := by
  obtain ⟨C₀, hC₀⟩ := centredPoleHalfShift_wasserstein_le (E := E) hdim
  refine ⟨C₀, ?_⟩
  intro X p T δ hδ hδ1 hreg hks htime hcurv s hss hsT has h₁ h₂ h₃ h₄
  have hδinv : 100 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hae : splittingStart T δ 1 = T - δ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hab : splittingStart T δ 1 < T + 100 := by rw [hae]; linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (splittingStart T δ 1) (T + 100)
      X.kernel := X.isKernel_restrict hks hab htime hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (splittingStart T δ 1) (T + 100) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ q ∈ Ioo s (T - 1 / 2), ∀ (x : X.data.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric q) x ξ ξ ≤
        deriv (fun u => (X.data.S.base.metric u).inner x ξ ξ) q := by
    intro q hq x ξ
    have hqreg : q ∈ X.domain.regular := hreg ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hh := (metricDerivAt X.data.S X.data.isSolution ⟨q, hqreg⟩ x ξ ξ).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hss hsT
    (by linarith : T - 1 / 2 ≤ T) (by linarith : T ≤ T + 100)
    (by linarith : T - 1 / 2 ≤ T + 1 / 2) (by linarith : T + 1 / 2 ≤ T + 100) hSR p p
  exact hmono.trans (hC₀ X p T δ hδ hδ1 hreg hks htime hcurv (T - 1 / 2) (T + 1 / 2) rfl rfl
    (hks.trans (hss.trans hsT)) (by linarith) h₂ (by linarith) h₄)

end RicciFlow.Bamler.Structure

end PoleShift

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (α2w), open: the limit-side bound passes to the rows, window `(a, 0)`.**
Bamler II, Definition 6.10 and Theorem 9.31(c), in the setting of
`CentredWindowChartPStarRadiusStatement`. If `r ∈ (a, t(S))` and
`d_{W₁}^{r}(ν_{o; r}, ν_{x; r}) ≤ Λ₁` on `S` (`o` at time `0`), then eventually, for all
`x ∈ S`, the supplied kernels of `X_{φ i}` satisfy
`d_{W₁}^{zᵢ - 1/2 + a}(ν_{pᵢ, zᵢ + 1/2}, ν_{Dg.map i x, Tᵢ + t(x)}) ≤ Λ₁ + 1`.

*Route.* The proved window-`-1` case `centredRowPoleKernelBound` (base `zᵢ - 1/2 = Tᵢ - 1`),
with `-1` replaced by `a`: (α2a) pointwise through `Dg.point_tendsto`, the pole convergence
`centredRowPoleConverges` and the generic `limitToRowKernelWasserstein_le` at a limit time in
`(a, r)`, then contraction down to `Tᵢ + a - 1`; (α2b) local uniformity by
`limitRowMapLocalDistance` (generic in `a`) and `IsCompact.induction_on`. Size: as
`CentredRowPolePointKernelBoundProof` + `CentredRowKernelLocalShiftProof` +
`CentredRowMapLocalDistanceProof`, about 1000 lines; beyond 400.

*Refute note.* Not vacuous (flat static rows, identity maps). The slack `+ 1` absorbs the
approximation. Junk: before `S ⊆ Dg.domain i` the point `Dg.map i x` is arbitrary; only an
eventual statement is made. `R.HasSingletonSlice 0` supplies `o`. Caveat: the generic
`limitRowMapLocalDistance` asks `shiftStart < a` for every row of the tail, while here only
`shiftStartᵢ = -(1/2 + δᵢ⁻¹) ≤ -100.5` is known for all rows; for `a < -100.5` the step must
use an eventual form (finitely many rows) — implementational, not mathematical. -/
def CentredWindowRowPoleKernelBoundStatement : Prop :=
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
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    Setting (limitRowWindow (h.limitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
      (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat →
    ∀ (r : R.times) (Λ₁ : ℝ≥0), a < (r : ℝ) → (∀ x ∈ S, r < x.time) →
    (∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
          (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞)) →
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ (s t : ℝ), s = (z (φ i)).time - 1 / 2 + a →
      t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1

/-- **`CentredWindowChartPStarRadiusStatement` (α) over (α2w).** (α1w): the time floor
`r ∈ (a, t(S))`, the point `o` of the time-`0` slice and `Λ₁` from
`kernelProbability_wassersteinOnePrimal_bounded_of_isCompact`; (α2w) gives the row bound and
(α3w) `centredPoleShift_window_le` the pole shift `C₀`, both at the base time `zᵢ - 1/2 + a`,
which lies in the slab once `δ_{φ i}⁻¹ ≥ 1/2 - a`; `Λ = |C₀| + Λ₁ + 2`. -/
theorem centredWindowChartPStarRadius_of_rowBound
    (h2 : CentredWindowRowPoleKernelBoundStatement.{u} E) :
    CentredWindowChartPStarRadiusStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat Dg S hSc
    hSsub
  -- (α1w) the limit side
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, hsub⟩ := hlim.2.2.2.2.1
  have hSt : ∀ x ∈ S, a < (x.time : ℝ) ∧ (x.time : ℝ) < 0 := by
    intro x hx
    obtain ⟨hsw, -⟩ := hSsub hx
    exact hsw
  obtain ⟨r, hr1, hr0, hrS⟩ := centredWindowLimitPole_time_floor R.flow ha S hSc hSt
  let r' : R.times := ⟨r, by rw [hR]; exact hr0.le⟩
  let t0 : R.times := ⟨0, h0⟩
  obtain ⟨pt⟩ := R.nonempty_slice t0
  have hrt0 : r' ≤ t0 := Subtype.coe_le_coe.1 hr0.le
  obtain ⟨Λ₁, hΛ⟩ := kernelProbability_wassersteinOnePrimal_bounded_of_isCompact R.flow hconc r'
    t0 hrt0 pt S hSc (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx))
  have hΛ₁ : ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r' ≤ o.time) (h₂ : r' ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r' o.time h₁ o.point)
          (R.flow.kernelProbability r' x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞) := by
    rintro ⟨⟨t, ht⟩, q⟩ hot x hx h₁ h₂
    change t = 0 at hot
    subst hot
    have hq : q = pt := @Subsingleton.elim _ hsub q pt
    subst hq
    exact hΛ x hx h₂
  -- (α2w) the rows, (α3w) the pole shift
  have hev := h2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat
    Dg S hSc hSsub r' Λ₁ hr1 (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx)) hΛ₁
  obtain ⟨C₀, hC₀⟩ := centredPoleShift_window_le (E := E) hdim
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tendsto.comp hlim.1.tendsto_atTop
  have hc : 0 < (1 / 2 - a)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨⟨|C₀| + (Λ₁ : ℝ) + 2, by positivity⟩, ?_⟩
  filter_upwards [hev, (tendsto_order.1 hδφ).2 _ hc] with i hi hd x hx
  have hinv : 1 / 2 - a < (δ (φ i))⁻¹ := by
    have := (inv_lt_inv₀ hc (h.pos (φ i))).2 hd
    rwa [inv_inv] at this
  obtain ⟨hsw, -⟩ := hSsub hx
  have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
  have eW : ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) = 1 / 2 - a :=
    Real.coe_toNNReal _ (by linarith)
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hks := h.kernelStart (φ i)
  have htm := h.time (φ i)
  have hae : splittingStart (z (φ i)).time (δ (φ i)) 1 = (z (φ i)).time - (δ (φ i))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hss : splittingStart (z (φ i)).time (δ (φ i)) 1 ≤
      (z (φ i)).time - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) := by
    rw [hae, eW]; linarith
  have hbase : (X (φ i)).kernelStart ≤
      (z (φ i)).time - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) := hks.trans hss
  have hxb : (z (φ i)).time ≤ (X (φ i)).time := by linarith
  have hy : (z (φ i)).time - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) ≤
      (h.limitRow Y hent (φ i)).T + (x.time : ℝ) := by
    rw [eW, hT]; linarith [hsw.1]
  have hyb : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
    rw [hT]; linarith [hsw.2]
  have hu : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤
      (z (φ i)).time + ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2, hT]; linarith [hsw.2]
  refine ⟨hbase, hxb, hy, hyb, hu, ?_⟩
  have hm1 : (z (φ i)).time - ((Real.toNNReal (1 / 2 - a) : ℝ≥0) : ℝ) ≤
      (z (φ i)).time + 1 / 2 := by
    rw [eW]; linarith
  have hm2 : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time := by linarith
  refine (riemannianWassersteinOne_toReal_triangle _ _
    (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
      (X (φ i)).isKernel hbase hm1 hm2 (p (φ i))) _).trans_lt ?_
  refine (add_le_add
    (hC₀ (X (φ i)) (p (φ i)) (z (φ i)).time (δ (φ i)) (h.pos _) (h.le _) (h.regular _) hks htm
      (h.radius _) _ hss (by rw [eW]; linarith) hbase _ hxb hm1 hm2)
    (hi x hx _ _ (by rw [eW]; ring) rfl hbase hm1 hm2 hy hyb)).trans_lt ?_
  change C₀ + ((Λ₁ : ℝ) + 1) < |C₀| + (Λ₁ : ℝ) + 2
  linarith [le_abs_self C₀]

/-- **The window-`a` coordinate sup bound over the single open child (α2w).** -/
theorem centredWindowChartCoordSup_of_rowBound
    (h2 : CentredWindowRowPoleKernelBoundStatement.{u} E) :
    CentredWindowChartCoordSupStatement.{u} E :=
  centredWindowChartCoordSup_of_pstarRadius (centredWindowChartPStarRadius_of_rowBound h2)

end RicciFlow.Bamler.Structure
