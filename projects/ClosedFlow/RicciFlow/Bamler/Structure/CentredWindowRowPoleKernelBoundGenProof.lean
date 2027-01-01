/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupGenSplit
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftGenProof
import RicciFlow.Bamler.Structure.CentredWindowRowKernelShiftAnyWindowProof

/-! # (α2w-Gen) the window row pole-kernel bound in dimension `n`, and its corollaries

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`) and
`Lem_splitting_map_HE_control_beyond` (lines 6454–6488); Bamler II, arXiv:2008.09298v2,
Definition 6.10 and Theorem 9.31(c). Job J205.

`centredWindowRowPoleKernelBoundGen` proves the open child
`CentredWindowRowPoleKernelBoundStatementGen` of J194
(`CentredChartFamilyCoordSupGenSplit.lean`). It is the dimension-free port of the `n = 4`
`centredWindowRowPoleKernelBound_of_anyWindow limitRowMapLocalDistanceAnyWindow`
(`CentredWindowRowPoleKernelBoundProof.lean:165`) together with its helpers, from
`CentredPastRows` to `CentredSplitRowsGen` and its rows `pastLimitRow` pointed at
`(pᵢ, sᵢ + 1/2)`:

* `CentredSplitRowsGen.pastRowSlab_wassersteinOnePrimal_eq` (port of
  `centredRowSlab_wassersteinOnePrimal_eq`, `CentredRowPolePointKernelBoundProof.lean:172`);
* `CentredSplitRowsGen.pastRowTwoPoint_wasserstein_le` (port of
  `rowTwoPoint_wasserstein_le_ls`, `CentredRowKernelLocalShiftProof.lean:119`);
* `centredWindowRowKernelLocalShiftGen` (port of `centredWindowRowKernelLocalShift`,
  `CentredWindowRowKernelShiftProof.lean:146`);
* `centredWindowRowPolePointKernelBoundGen` (port of `centredWindowRowPolePointKernelBound`,
  `CentredWindowRowPoleKernelBoundProof.lean:75`).

The map-distance bound is the proved generic `limitRowMapLocalDistanceAnyWindow` (bare
`LimitRow`), applied to `pastLimitRow` directly (no case split on `shiftStart`). Reused unchanged:
`centredRowPoleConverges`, `limitToRowKernelWasserstein_le`,
`LimitRow.exists_wassersteinOne_drift_le`.

Corollaries: `centredWindowChartCoordSupGen`, `centredChartFamilyCoordSupGen` (J194 closers) and,
through J193's `_of_coordSup` closers, `centredLimitSpaceTimeChartFamilyGen`,
`centredLimitTieSpaceTimeSliceGen`, `centredLimitSplitSmoothGen`.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, `hBoot`, all-`φ` or all-`Δ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row lemmas (ports of the `CentredPastRows` ones) -/

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

/-- Eventually `δ_{φ i}⁻¹ ≥ 1/2 - a`: the window base time `sᵢ - 1/2 + a` is in the slab
(port of `CentredPastRows.eventually_window_inv`). -/
theorem pastEventuallyWindowInv (h : CentredSplitRowsGen n Φ A X y s p B δ D) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ i in atTop, 1 / 2 - a ≤ (δ (φ i))⁻¹ := by
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tol_tendsto.comp hφ.tendsto_atTop
  have hc : 0 < (1 / 2 - a)⁻¹ := inv_pos.2 (by linarith)
  filter_upwards [(tendsto_order.1 hδφ).2 _ hc] with i hd
  have := (inv_lt_inv₀ hc (h.tol_pos (φ i))).2 hd
  rw [inv_inv] at this
  exact this.le

variable [NeZero (Module.finrank ℝ E)]

/-- The kernel start of the limit row is the slab start `sᵢ - δᵢ⁻¹`. -/
theorem pastLimitRow_splittingStart_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    splittingStart (h.pastLimitRow Y hent i).T (h.pastLimitRow Y hent i).tolerance 1 =
      splittingStart (s i) (δ i) 1 := by
  change splittingStart (s i + 1 / 2)
      (s i + 1 / 2 - splittingStart (s i) (δ i) 1)⁻¹ 1 = _
  simp only [splittingStart, inv_inv, one_pow, mul_one]
  ring

/-- On the slab the supplied conjugate kernels of `X i` are those of the limit row. -/
theorem conjugateKernelProbability_eq_pastLimitRow
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) (hent : h.PastPoleEntropy Y) (i : ℕ)
    {σ τ : ℝ} (has : (X i).kernelStart ≤ σ) (hστ : σ ≤ τ) (hτX : τ ≤ (X i).time)
    (hσ : splittingStart (h.pastLimitRow Y hent i).T (h.pastLimitRow Y hent i).tolerance 1 ≤ σ)
    (hτ : τ ≤ (h.pastLimitRow Y hent i).T) (q : (X i).data.M) :
    conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has hστ
        hτX q =
      conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
        (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσ hστ hτ q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_conjugateKernelProbability]
  rw [h.pastLimitRow_splittingStart_eq Y hent i] at hσ
  have hτ' : τ ≤ s i + 1 / 2 := hτ
  symm
  rcases eq_or_lt_of_le hστ with rfl | hlt
  · exact (conjugateKernelMeasure_self _ _ _ _).trans (conjugateKernelMeasure_self _ _ _ _).symm
  · refine conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' => ?_
    exact (X i).atRegularPole_kernel_eq _ _ (h.pastStartLt i) (h.pastSlab i) (h.kernel_start i)
      (by linarith [h.pole_after i]) hσ hlt hτ' q y'

/-- **Two row kernels at nearby space-time points** (port of `rowTwoPoint_wasserstein_le_ls`).
For `s ≤ t ≤ t' ≤ Tᵢ` on the regular slab,
`d_{W₁}^{s}(ν_{q, t}, ν_{q', t'}) ≤ d_t(q, q') + d_{W₁}^{t}(ν_{q', t'; t}, δ_{q'})`. -/
theorem pastRowTwoPoint_wasserstein_le (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) (q q' : (X i).data.M) {σ t t' : ℝ}
    (hss : splittingStart (s i) (δ i) 1 ≤ σ) (htt' : t ≤ t')
    (ht'T : t' ≤ (h.pastLimitRow Y hent i).T)
    (has : (X i).kernelStart ≤ σ) (h₁ : σ ≤ t) (h₂ : t ≤ (X i).time) (h₃ : σ ≤ t')
    (h₄ : t' ≤ (X i).time) :
    (riemannianWassersteinOne ((X i).data.S.base.metric σ)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has h₁
        h₂ q)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has h₃
        h₄ q')).toReal ≤
      (riemannianEDistOf ((X i).data.S.base.metric t) q q').toReal +
      (riemannianWassersteinOne ((h.pastLimitRow Y hent i).S.base.metric t)
        (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
          (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel
          ((h.pastLimitRow_splittingStart_eq Y hent i).trans_le (hss.trans h₁)) htt' ht'T q')
        (Measure.dirac q').toProbabilityMeasure).toReal := by
  have hσs : splittingStart (h.pastLimitRow Y hent i).T (h.pastLimitRow Y hent i).tolerance 1 ≤
      σ := (h.pastLimitRow_splittingStart_eq Y hent i).trans_le hss
  have htT : t ≤ (h.pastLimitRow Y hent i).T := htt'.trans ht'T
  have hσt := hσs.trans h₁
  rw [h.conjugateKernelProbability_eq_pastLimitRow Y hent i has h₁ h₂ hσs htT q,
    h.conjugateKernelProbability_eq_pastLimitRow Y hent i has h₃ h₄ hσs ht'T q']
  have hmono : (riemannianWassersteinOne ((h.pastLimitRow Y hent i).S.base.metric σ)
      (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
        (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσs h₁ htT q)
      (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
        (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσs h₃ ht'T q')).toReal ≤
      (riemannianWassersteinOne ((h.pastLimitRow Y hent i).S.base.metric t)
      (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
        (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσt le_rfl htT q)
      (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
        (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσt htt' ht'T
          q')).toReal :=
    (h.pastLimitRow Y hent i).heatKernel.conjugateKernelDistance_mono
      (h.pastLimitRow Y hent i).locallySmooth hσs h₁ le_rfl htT htt' ht'T
      (fun r hr => (h.pastLimitRow Y hent i).slab_superRicci' r
        ⟨hσs.trans_lt hr.1, hr.2.trans_le htT⟩) q q'
  rw [conjugateKernelProbability_self] at hmono
  have htri := riemannianWassersteinOne_toReal_triangle
    ((h.pastLimitRow Y hent i).S.base.metric t)
    (Measure.dirac q).toProbabilityMeasure (Measure.dirac q').toProbabilityMeasure
    (conjugateKernelProbability (h.pastLimitRow Y hent i).S.base.metric
      (h.pastLimitRow Y hent i).K (h.pastLimitRow Y hent i).heatKernel hσt htt' ht'T q')
  rw [riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm
    ((h.pastLimitRow Y hent i).S.base.metric t) (Measure.dirac q').toProbabilityMeasure] at htri
  exact hmono.trans htri

/-- **The slab cost is the supplied Riemannian `W₁`** (port of
`centredRowSlab_wassersteinOnePrimal_eq`). For `Z = h.pastLimitRow Y hent j` and a slab time `τ`
strictly before the times of two slab points `q₁, q₂`, the slab-pair `W₁` of their kernels at
`τ` is the `g(Tⱼ + τ)`-Wasserstein distance of the supplied kernels of `X j`. -/
theorem pastRowSlab_wassersteinOnePrimal_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) (j : ℕ)
    (τ : (h.pastLimitRow Y hent j).slabPair.times)
    (q₁ q₂ : (h.pastLimitRow Y hent j).slabPair.flow.SpaceTime)
    (hτ₁ : (τ : ℝ) < q₁.time) (hτ₂ : (τ : ℝ) < q₂.time) (h₁ : τ ≤ q₁.time)
    (h₂ : τ ≤ q₂.time) (x₁ x₂ : (X j).data.M) (hx₁ : Subtype.val q₁.point = x₁)
    (hx₂ : Subtype.val q₂.point = x₂) (σ u₁ u₂ : ℝ) (hσ : σ = (h.pastLimitRow Y hent j).T + τ)
    (hu₁ : u₁ = (h.pastLimitRow Y hent j).T + q₁.time)
    (hu₂ : u₂ = (h.pastLimitRow Y hent j).T + q₂.time)
    (has : (X j).kernelStart ≤ σ) (k₁ : σ ≤ u₁) (k₂ : u₁ ≤ (X j).time) (k₃ : σ ≤ u₂)
    (k₄ : u₂ ≤ (X j).time) :
    wassersteinOnePrimal
        ((h.pastLimitRow Y hent j).slabPair.flow.kernelProbability τ q₁.time h₁ q₁.point)
        ((h.pastLimitRow Y hent j).slabPair.flow.kernelProbability τ q₂.time h₂ q₂.point) =
      riemannianWassersteinOne ((X j).data.S.base.metric σ)
        (conjugateKernelProbability (X j).data.S.base.metric (X j).kernel (X j).isKernel has
          k₁ k₂ x₁)
        (conjugateKernelProbability (X j).data.S.base.metric (X j).kernel (X j).isKernel has
          k₃ k₄ x₂) := by
  obtain ⟨t₁, q₁⟩ := q₁
  obtain ⟨t₂, q₂⟩ := q₂
  change (τ : ℝ) < t₁ at hτ₁
  change (τ : ℝ) < t₂ at hτ₂
  change τ ≤ t₁ at h₁
  change τ ≤ t₂ at h₂
  subst hx₁ hx₂ hσ hu₁ hu₂
  have hT : (h.pastLimitRow Y hent j).T = s j + 1 / 2 := rfl
  have hst := h.pastLimitRow_shiftStart Y hent j
  have hinv := h.pastInvGe j
  have hτ0 : (h.pastLimitRow Y hent j).shiftStart ≤ (τ : ℝ) := τ.2.1
  have ht₁ : (t₁ : ℝ) ≤ 0 := t₁.2.2
  have ht₂ : (t₂ : ℝ) ≤ 0 := t₂.2.2
  have hzX : s j + 1 / 2 ≤ (X j).time := by linarith [h.pole_after j]
  have ha : splittingStart (s j) (δ j) 1 ≤ (h.pastLimitRow Y hent j).T + τ := by
    rw [hT]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  refine (ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel
    (h.pastLimitRow Y hent j).slabConjugate τ t₁ t₂ h₁ h₂ q₁ q₂).trans ?_
  have e2 := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc
    (h.pastLimitRow Y hent j).shift_isRicciFlowOn
    (h.pastLimitRow Y hent j).shift_isEvolvingHeatKernelOn
    (h.pastLimitRow Y hent j).shiftStart_lt subset_rfl τ t₁ t₂ hτ0 h₁ h₂ ht₁ ht₂
    (show (X j).data.M from q₁.val) (show (X j).data.M from q₂.val)
  dsimp only at e2
  refine e2.trans ?_
  have key : ∀ (g g' : SmoothRiemannianMetric 𝓘(ℝ, E) (X j).data.M)
      (μ ν μ' ν' : ProbabilityMeasure (X j).data.M), g = g' →
      (μ : Measure (X j).data.M) = μ' → (ν : Measure (X j).data.M) = ν' →
      riemannianWassersteinOne g μ ν = riemannianWassersteinOne g' μ' ν' := by
    rintro g g' μ ν μ' ν' rfl hμ hν
    rw [Subtype.ext hμ, Subtype.ext hν]
  have hmeas : ∀ (t : ℝ) (_ : (τ : ℝ) < t) (_ : t ≤ 0) (q : (X j).data.M),
      conjugateKernelMeasure (h.pastLimitRow Y hent j).shiftMetric
          (h.pastLimitRow Y hent j).shiftKernel t q τ =
        conjugateKernelMeasure (X j).data.S.base.metric (X j).kernel
          ((h.pastLimitRow Y hent j).T + t) q ((h.pastLimitRow Y hent j).T + τ) := by
    intro t hτt ht0 q
    rw [LimitRow.shift_conjugateKernelMeasure_gen]
    exact conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' =>
      (X j).atRegularPole_kernel_eq _ _ (h.pastStartLt j) (h.pastSlab j) (h.kernel_start j) hzX
        ha (by linarith) (by rw [hT]; linarith) q y'
  refine key _ _ _ _ _ _ ?_ (hmeas t₁ hτ₁ ht₁ _) (hmeas t₂ hτ₂ ht₂ _)
  rw [LimitRow.shiftMetric_apply]
  rfl

end CentredSplitRowsGen

/-! ## (α2b-Gen) and (α2a-Gen) on the window `(a, 0)` -/

section Window

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- **(α2b-Gen) the local shift of row kernels on the window `(a, 0)`** (port of
`centredWindowRowKernelLocalShift`). Every `x ∈ S` has a neighbourhood `U` such that eventually,
for all `x' ∈ U ∩ S`,
`d_{W₁}^{sᵢ - 1/2 + a}(ν_{Dg.map i x, Tᵢ + t(x)}, ν_{Dg.map i x', Tᵢ + t(x')}) ≤ 1/2`. -/
theorem centredWindowRowKernelLocalShiftGen (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {a : ℝ} {M : ℕ} (ha : a < 0)
    {hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
    (hd : ∀ x ∈ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
        riemannianEDistOf ((X (φ i)).data.S.base.metric ((h.pastLimitRow Y hent (φ i)).T + τ))
          (Dg.map i x) (Dg.map i x') ≤ ENNReal.ofReal ε)
    (S : Set R.flow.SpaceTime) (hSc : IsCompact S)
    (hSsub : S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat)
    (x : R.flow.SpaceTime) (hx : x ∈ S) :
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U ∩ S, ∀ (σ t t' : ℝ),
      σ = s (φ i) - 1 / 2 + a → t = (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) →
      t' = (h.pastLimitRow Y hent (φ i)).T + (x'.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ σ) (h₁ : σ ≤ t) (h₂ : t ≤ (X (φ i)).time)
        (h₃ : σ ≤ t') (h₄ : t' ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric σ)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (Dg.map i x))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x'))).toReal ≤ 1 / 2 := by
  obtain ⟨r₀, hr₀, hrad⟩ := Dg.radius_lower S hSc hSsub
  obtain ⟨C₁, hC₁, hdrift⟩ := LimitRow.exists_wassersteinOne_drift_le.{u} (E := E)
  have hHn := Hn_pos (Module.finrank ℝ E)
  set K₀ : ℝ := C₁ + 2 * Real.sqrt (Hn (Module.finrank ℝ E)) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  set ρ : ℝ := min (r₀ / 2) (1 / (4 * K₀)) with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hρK : K₀ * ρ ≤ 1 / 4 := by
    have h1 : ρ ≤ 1 / (4 * K₀) := min_le_right _ _
    calc K₀ * ρ ≤ K₀ * (1 / (4 * K₀)) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨U₂, hU₂, hev⟩ := hd x (hSsub hx) (1 / 4) (by norm_num)
  have hU₁ : {x' : R.flow.SpaceTime | |(x'.time : ℝ) - x.time| < ρ ^ 2} ∈ 𝓝 x := by
    have hc : Continuous fun x' : R.flow.SpaceTime => |(x'.time : ℝ) - x.time| :=
      (R.flow.continuous_time.sub continuous_const).abs
    refine hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp only [sub_self, abs_zero]
    positivity
  refine ⟨_, inter_mem hU₁ hU₂, ?_⟩
  filter_upwards [hrad, hev, h.pastEventuallyWindowInv hlim.1 ha] with i hi hdi hinv x' hx' σ t
    t' hs ht ht' has h₁ h₂ h₃ h₄
  obtain ⟨hsw, -⟩ := hSsub hx
  obtain ⟨hsw', -⟩ := hSsub hx'.2
  have hT : (h.pastLimitRow Y hent (φ i)).T = s (φ i) + 1 / 2 := rfl
  have hss : splittingStart (s (φ i)) (δ (φ i)) 1 ≤ σ := by
    rw [hs]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hgap : |(x'.time : ℝ) - x.time| < ρ ^ 2 := hx'.1.1
  rw [abs_lt] at hgap
  -- the drift bound at a point of `S`, at its own time
  have hdr : ∀ (x₀ : R.flow.SpaceTime), x₀ ∈ S → ∀ (u u' : ℝ),
      u' = (h.pastLimitRow Y hent (φ i)).T + (x₀.time : ℝ) → σ < u → u ≤ u' →
      u' - u ≤ ρ ^ 2 →
      ∀ (hu₁ : splittingStart (h.pastLimitRow Y hent (φ i)).T
          (h.pastLimitRow Y hent (φ i)).tolerance 1 ≤ u) (hu₂ : u ≤ u')
        (hu₃ : u' ≤ (h.pastLimitRow Y hent (φ i)).T),
      (riemannianWassersteinOne ((h.pastLimitRow Y hent (φ i)).S.base.metric u)
        (conjugateKernelProbability (h.pastLimitRow Y hent (φ i)).S.base.metric
          (h.pastLimitRow Y hent (φ i)).K (h.pastLimitRow Y hent (φ i)).heatKernel hu₁ hu₂ hu₃
          (Dg.map i x₀))
        (Measure.dirac (Dg.map i x₀)).toProbabilityMeasure).toReal ≤ K₀ * ρ := by
    intro x₀ hx₀ u u' hu' hsu huu' hgu hu₁ hu₂ hu₃
    obtain ⟨hsw₀, -⟩ := hSsub hx₀
    have hst : splittingStart (h.pastLimitRow Y hent (φ i)).T
        (h.pastLimitRow Y hent (φ i)).tolerance 1 < u := by
      rw [h.pastLimitRow_splittingStart_eq Y hent (φ i)]; linarith
    have hu'T : u' < (h.pastLimitRow Y hent (φ i)).T := by rw [hu']; linarith [hsw₀.2]
    have hr : ENNReal.ofReal ρ <
        curvatureRadius (h.pastLimitRow Y hent (φ i)).S (Dg.map i x₀) u' := by
      rw [hu']
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hρr).trans_le (hi x₀ hx₀)
    have := hdrift (h.pastLimitRow Y hent (φ i)) (Dg.map i x₀) hρpos hu₁ hu₂ hu₃ hst hu'T hgu hr
    calc _ ≤ C₁ * ρ + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * ρ) := this
      _ = K₀ * ρ := by rw [hK₀]; ring
  have hcomm : ∀ (τ : ℝ) (a b : (X (φ i)).data.M),
      riemannianEDistOf ((X (φ i)).data.S.base.metric τ) a b =
        riemannianEDistOf ((X (φ i)).data.S.base.metric τ) b a := by
    intro τ a b
    rw [← riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_dirac]
  rcases le_total t t' with htt' | ht't
  · have ht'T : t' ≤ (h.pastLimitRow Y hent (φ i)).T := by rw [ht', hT]; linarith [hsw'.2]
    have key := h.pastRowTwoPoint_wasserstein_le Y hent (φ i) (Dg.map i x) (Dg.map i x') hss
      htt' ht'T has h₁ h₂ h₃ h₄
    have hd1 := hdi x' hx'.1.2 x.time (Or.inl rfl)
    rw [← ht] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : σ < t := by rw [hs, ht]; linarith [hsw.1]
    have hdd := hdr x' hx'.2 t t' ht' hst htt' (by rw [ht, ht']; linarith)
      ((h.pastLimitRow_splittingStart_eq Y hent (φ i)).trans_le (hss.trans h₁)) htt' ht'T
    linarith
  · have htT : t ≤ (h.pastLimitRow Y hent (φ i)).T := by rw [ht, hT]; linarith [hsw.2]
    rw [riemannianWassersteinOne_comm]
    have key := h.pastRowTwoPoint_wasserstein_le Y hent (φ i) (Dg.map i x') (Dg.map i x) hss
      ht't htT has h₃ h₄ h₁ h₂
    have hd1 := hdi x' hx'.1.2 x'.time (Or.inr rfl)
    rw [← ht', hcomm] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : σ < t' := by rw [hs, ht']; linarith [hsw'.1]
    have hdd := hdr x hx t' t ht hst ht't (by rw [ht, ht']; linarith)
      ((h.pastLimitRow_splittingStart_eq Y hent (φ i)).trans_le (hss.trans h₃)) ht't htT
    linarith

/-- **(α2a-Gen) on the window `(a, 0)`** (port of `centredWindowRowPolePointKernelBound`). For
`x ∈ S`, eventually the supplied-kernel `W₁` at `sᵢ - 1/2 + a = Tᵢ + (a - 1)` between
`ν_{pᵢ, sᵢ + 1/2}` and `ν_{Dg.map i x, Tᵢ + t(x)}` is `≤ Λ₁ + 1/2`. -/
theorem centredWindowRowPolePointKernelBoundGen (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {a : ℝ} {M : ℕ} (ha : a < 0)
    {hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
    (S : Set R.flow.SpaceTime)
    (hSsub : S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat)
    (r : R.times) (Λ₁ : ℝ≥0) (hr1 : a < (r : ℝ)) (hrS : ∀ x ∈ S, r < x.time)
    (hΛ₁ : ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
          (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞))
    (x : R.flow.SpaceTime) (hx : x ∈ S) :
    ∀ᶠ i in atTop, ∀ (σ t : ℝ), σ = s (φ i) - 1 / 2 + a →
      t = (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ σ) (h₁ : σ ≤ s (φ i) + 1 / 2)
        (h₂ : s (φ i) + 1 / 2 ≤ (X (φ i)).time) (h₃ : σ ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric σ)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1 / 2 := by
  obtain ⟨hxw, -⟩ := hSsub hx
  have hrx : r < x.time := hrS x hx
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : R.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  obtain ⟨xs, hxs, hxsc⟩ := centredRowPoleConverges Y (h.pastLimitRow Y hent) φ R C hlim o rfl
  -- eventually the slab of row `φ i` reaches back to `a - 1`
  have hsh : ∀ k, (h.pastLimitRow Y hent (φ k)).shiftStart = -(1 / 2 + (δ (φ k))⁻¹) :=
    fun k => h.pastLimitRow_shiftStart Y hent (φ k)
  have hev₀ : ∀ᶠ k in atTop, (h.pastLimitRow Y hent (φ k)).shiftStart ≤ a - 1 := by
    filter_upwards [h.pastEventuallyWindowInv hlim.1 ha] with k hk
    rw [hsh k]; linarith
  have hneg : ∀ k, (h.pastLimitRow Y hent (φ k)).shiftStart < 0 := by
    intro k; rw [hsh k]; linarith [h.pastInvGe (φ k)]
  -- the times `max (t(x)) shiftStartₖ`, eventually `t(x)`
  set sq : ℕ → ℝ := fun k => max (x.time : ℝ) (h.pastLimitRow Y hent (φ k)).shiftStart
  have hsqev : ∀ᶠ k in atTop, sq k = x.time := by
    filter_upwards [hev₀] with k hk
    exact max_eq_left (by linarith [hxw.1])
  have hsqt : Tendsto sq atTop (𝓝 (x.time : ℝ)) :=
    tendsto_const_nhds.congr' (hsqev.mono fun _ hk => hk.symm)
  obtain ⟨xs', hxs', hxsc'⟩ := Dg.point_tendsto x (hSsub hx) sq hsqt
    fun k => ⟨le_max_right _ _, max_lt hxw.2 (hneg k)⟩
  have hsR : a - 1 ∈ R.times := by
    rw [hlim.2.1]
    exact show a - 1 ≤ 0 by linarith
  have hro : r < o.time := show (r : ℝ) < 0 from (show (r : ℝ) < x.time from hrx).trans hxw.2
  have hord : (limitRowFamily (h.pastLimitRow Y hent) φ R (none.map id)).times.OrdConnected := by
    rw [show (limitRowFamily (h.pastLimitRow Y hent) φ R (none.map id)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map id))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x xs xs' hxsc
    hxsc' ⟨a - 1, hsR⟩ r hro hrx (show a - 1 < (r : ℝ) by linarith) (Λ₁ : ℝ≥0∞)
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num))
    (hΛ₁ o rfl x hx hro.le hrx.le)
  filter_upwards [hev, hev₀, hsqev] with i hi hshi hsqi
  intro σ t hs ht has h₁ h₂ h₃ h₄
  have hτm : a - 1 ∈ (h.pastLimitRow Y hent (φ i)).slabPair.times :=
    ⟨hshi, by linarith⟩
  have hx0 : ((xs i).time : ℝ) = 0 := (hxs i).1
  have hxt : ((xs' i).time : ℝ) = x.time := (hxs' i).1.trans hsqi
  have hτ₁ : a - 1 < (xs i).time := by rw [hx0]; linarith
  have hτ₂ : a - 1 < (xs' i).time := by rw [hxt]; linarith [hxw.1]
  have hb := hi ⟨a - 1, hτm⟩ le_rfl hτ₁.le hτ₂.le
  have heq := CentredSplitRowsGen.pastRowSlab_wassersteinOnePrimal_eq h Y hent (φ i)
    ⟨a - 1, hτm⟩ (xs i) (xs' i) hτ₁ hτ₂ hτ₁.le hτ₂.le (p (φ i)) (Dg.map i x) (hxs i).2
    (hxs' i).2 σ (s (φ i) + 1 / 2) t
    (by rw [hs]; change _ = s (φ i) + 1 / 2 + (a - 1); ring)
    (by rw [hx0, add_zero]) (by rw [ht, hxt]) has h₁ h₂ h₃ h₄
  rw [← heq]
  have hfin : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [← hfin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hb

end Window

/-! ## (α2w-Gen) and the corollaries -/

/-- **(α2w-Gen) `CentredWindowRowPoleKernelBoundStatementGen`, proved** (port of
`centredWindowRowPoleKernelBound_of_anyWindow limitRowMapLocalDistanceAnyWindow`). For `x ∈ S`
take `U` from `centredWindowRowKernelLocalShiftGen` (map distance from the generic
`limitRowMapLocalDistanceAnyWindow`); on `U ∩ S` the triangle inequality at `sᵢ - 1/2 + a`
through `ν_{Dg.map i x}` gives `(Λ₁ + 1/2) + 1/2`; `IsCompact.induction_on` covers `S`. -/
theorem centredWindowRowPoleKernelBoundGen {n : ℕ} :
    CentredWindowRowPoleKernelBoundStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat Dg S hSc hSsub r
    Λ₁ hr1 hrS hΛ₁
  refine hSc.induction_on (p := fun U : Set R.flow.SpaceTime =>
    ∀ᶠ i in atTop, ∀ x ∈ U, ∀ (σ t : ℝ),
      σ = s (φ i) - 1 / 2 + a → t = (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ σ) (h₁ : σ ≤ s (φ i) + 1 / 2)
        (h₂ : s (φ i) + 1 / 2 ≤ (X (φ i)).time) (h₃ : σ ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric σ)
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₁ h₂ (p (φ i)))
        (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
          (X (φ i)).isKernel has h₃ h₄ (Dg.map i x))).toReal ≤ (Λ₁ : ℝ) + 1)
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x)
  · intro U V hUV hV
    filter_upwards [hV] with i hi x hx
    exact hi x (hUV hx)
  · intro U V hU hV
    filter_upwards [hU, hV] with i hiU hiV x hx
    rcases hx with hx | hx
    · exact hiU x hx
    · exact hiV x hx
  · intro x hx
    obtain ⟨U, hU, hev⟩ := centredWindowRowKernelLocalShiftGen h Y hent hlim ha Dg
      (fun x' hx' ε hε => by
        exact limitRowMapLocalDistanceAnyWindow (h.pastLimitRow Y hent)
          (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim a M hSet hI hIn hcompat
          Dg.toLimitRowSpacetimeMapsAlong' x' hx' ε hε)
      S hSc hSsub x hx
    refine ⟨S ∩ U, inter_mem_nhdsWithin S hU, ?_⟩
    have hpt := centredWindowRowPolePointKernelBoundGen h Y hent hlim ha Dg S hSsub r Λ₁ hr1
      hrS hΛ₁ x hx
    filter_upwards [hpt, hev] with i hi hiU x' hx' σ t hs ht has h₁ h₂ h₃ h₄
    obtain ⟨hsw, -⟩ := hSsub hx
    have hT : (h.pastLimitRow Y hent (φ i)).T = s (φ i) + 1 / 2 := rfl
    have hm₁ : σ ≤ (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) := by
      rw [hT, hs]; linarith [hsw.1]
    have hm₂ : (h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
      rw [hT]; linarith [hsw.2, h.pole_after (φ i)]
    refine (riemannianWassersteinOne_toReal_triangle _ _
      (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
        (X (φ i)).isKernel has hm₁ hm₂ (Dg.map i x)) _).trans ?_
    have e1 := hi σ _ hs rfl has h₁ h₂ hm₁ hm₂
    have e2 := hiU x' ⟨hx'.2, hx'.1⟩ σ _ t hs rfl ht has hm₁ hm₂ h₃ h₄
    linarith

/-- **The window-`a` coordinate sup bound in dimension `n`, with no open children.** -/
theorem centredWindowChartCoordSupGen {n : ℕ} :
    CentredWindowChartCoordSupStatementGen.{u} E n :=
  centredWindowChartCoordSupGen_of_rowBound centredWindowRowPoleKernelBoundGen

/-- **The chart-family coordinate sup bound in dimension `n` (CoordSup-Gen), with no open
children.** -/
theorem centredChartFamilyCoordSupGen {n : ℕ} :
    CentredChartFamilyCoordSupStatementGen.{u} E n :=
  centredChartFamilyCoordSupGen_of_rowBound centredWindowRowPoleKernelBoundGen

/-- **The space-time chart family in dimension `n`, with no open children.** -/
theorem centredLimitSpaceTimeChartFamilyGen {n : ℕ} :
    CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n :=
  centredLimitSpaceTimeChartFamilyGen_of_coordSup centredChartFamilyCoordSupGen

/-- **The space-time slice child in dimension `n`, with no open children.** -/
theorem centredLimitTieSpaceTimeSliceGen {n : ℕ} :
    CentredLimitTieSpaceTimeSliceStatementGen.{u} E n :=
  centredLimitTieSpaceTimeSliceGen_of_coordSup centredChartFamilyCoordSupGen

/-- **Child (a1-S) in dimension `n`, with no open children.** -/
theorem centredLimitSplitSmoothGen {n : ℕ} :
    CentredLimitSplitSmoothStatementGen.{u} E n :=
  centredLimitSplitSmoothGen_of_coordSup centredChartFamilyCoordSupGen

end RicciFlow.Bamler.Structure
