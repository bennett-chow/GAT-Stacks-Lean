/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredBaseEntropyProof
import RicciFlow.Bamler.Structure.CentredBaseRowStaticProof
import RicciFlow.Bamler.Structure.CentredBaseRowSlabIdentificationProof
import RicciFlow.Bamler.Structure.CentredBaseRowTransportChildren
import RicciFlow.Bamler.Structure.CentredRegularRicciTransportProof
import RicciFlow.Bamler.Structure.LimitRowChartTimesNontrivialProof
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute

/-! # `Ric ≡ 0` on `ℛ_{(-∞,-1)}` in dimension `n` (decay child 4)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`) and 7136 (`Thm_limit_from_static`). This proves
`CentredLimitPastRicciFlatStatementGen E n` (child 4 of `CentredPastCurvatureDecayGenSplit.lean`,
job J52) over the sibling child 2, the Claim `CentredLimitCentreClaimStatementGen E n`. It is the
line-for-line port of the `n = 4` proof `centredLimitPastRicciFlat_of_children_closed`
(`CentredLimitFlatComponentChildren.lean:474`) with its proved `n = 4` children:

* `centredBaseEntropy` (`CentredBaseEntropyProof.lean`) ↦ `CentredSplitRowsGen.baseEntropy`;
* `centredBaseRowStatic` (`CentredBaseRowStaticProof.lean`) ↦ `CentredSplitRowsGen.baseRow_static`;
* `centredLimitBaseChangeRicci` (`CentredLimitBaseChangeRicciClosed.lean`) ↦
  `CentredSplitRowsGen.baseChangeRicci`, through K1 (`centredBaseChangeFlowIsometry_of_children`
  over `centredBaseRowSlabIdentification` and `centredBaseRowTransport`) ↦
  `CentredSplitRowsGen.slabIdentification`, `transport`, `baseChangeFlowIsometry`.

The dimension-free pieces are reused unchanged: `RowSlabShift.isAEIsometricOn_repointed_shift`,
the `RowTransport` tools, `exists_flowIsometry_restrict_open`, K2 `centredRegularRicciTransport`,
K3 `limitRowChartTimesNontrivial`, `regularChart_ricci_eq_zero_of_interior`,
`limitRowSubseqSlabLimit`, and Theorem 15.60 (1)
`thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue`. The `n = 4` row bundle
(`e`, `w`, `T₀`, `L`, `z`) is replaced by `CentredSplitRowsGen n (fiberFloorGen (n - 2))` with row
times `s`; only the fields `tol_*`, `regular`, `kernel_start`, `pole_after`, `entropy_lower` and
`static` are read, so nothing depends on `n` or on the fiber floor. The working-assumption binder
is not used (as at `n = 4`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

/-! ## The base rows, pointed at the static point `(pᵢ, sᵢ)` -/

theorem baseLt (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    splittingStart (s i) (δ i) 1 < s i := by
  linarith [h.pastStartAdd i]

theorem baseSlab (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    Icc (splittingStart (s i) (δ i) 1) (s i) ⊆ (X i).domain.regular :=
  (Icc_subset_Icc le_rfl (by linarith)).trans (h.regular i)

variable [NeZero (Module.finrank ℝ E)]

/-- The row with its genuine kernel on the regular slab `[sᵢ - δᵢ⁻¹, sᵢ]`, pole time `sᵢ`
(port of `CentredPastRows.basePole`). -/
def basePole (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    ClosedUnitRicciSource.{u} E :=
  (X i).atRegularPole (splittingStart (s i) (δ i) 1) (s i) (h.baseLt i) (h.baseSlab i)

theorem basePole_slab (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    (h.basePole i).HasRegularKernelSlab :=
  ⟨h.baseLt i, h.baseSlab i⟩

/-- The entropy bound `𝒩_{pᵢ, sᵢ}(1) ≥ -Y` at the static point, for the regular-slab kernel. -/
abbrev BaseEntropy (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) : Prop :=
  ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (h.basePole i).kernel
    (s i - 1) (s i) (p i)

/-- **The base rows** (port of `CentredPastRows.baseRow`): the rows as limit rows pointed at the
static point `(pᵢ, sᵢ)` (paper time `-1`, line 7123), on `[sᵢ - δᵢ⁻¹, sᵢ]`, tolerance `δᵢ`. -/
@[reducible] def baseRow (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.BaseEntropy Y) (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := RealTimeInterval.closed (splittingStart (s i) (δ i) 1) (s i) (h.baseLt i).le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (h.basePole i).isRicciFlowOn_kernelSlab (h.basePole_slab i)
  K := (h.basePole i).kernel
  kernel := (h.basePole i).isEvolvingHeatKernelOn_kernelSlab (h.basePole_slab i)
  p := p i
  T := s i
  tolerance := δ i
  tolerance_mem := ⟨h.tol_pos i, by linarith [h.tol_le i]⟩
  window := subset_rfl
  entropy := hent i

theorem baseRow_tolerance_tendsto (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.BaseEntropy Y) :
    Tendsto (fun i => (h.baseRow Y hent i).tolerance) atTop (𝓝 0) :=
  h.tol_tendsto

/-! ## Base entropy and base staticity (ports of `centredBaseEntropy`, `centredBaseRowStatic`) -/

/-- **Base entropy** (port of `centredBaseEntropy`; Bamler I Proposition 5.2(1)): the row
binder at scale `δᵢ⁻¹`, moved to the regular-slab kernel and to scale `1 ≤ δᵢ⁻¹`. -/
theorem baseEntropy (h : CentredSplitRowsGen n Φ A X y s p B δ D) : h.BaseEntropy A := by
  intro i
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  set a := splittingStart (s i) (δ i) 1
  set T := s i
  have hsT : a + 100 ≤ T := h.pastStartAdd i
  have hTX : T ≤ (X i).time := by linarith [h.pole_after i]
  have hJ : Icc a T ⊆ (X i).domain.regular := h.baseSlab i
  set X' := h.basePole i
  have hK : IsEvolvingHeatKernel (X i).data.S.family.metric a T X'.kernel := X'.isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a T ⊆ (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc a T ⊆ (X i).domain.carrier := hJ.trans (X i).domain.regular_subset
  have hN' : -A ≤ pointedNashEntropy (X i).data.S.base.metric X'.kernel a T (p i) := by
    have hrow := pointedNashEntropy_eq_of_kernel_row_eq (X i).data.S.base.metric fun x =>
      (X i).atRegularPole_kernel_eq a T (h.baseLt i) (h.baseSlab i) (h.kernel_start i) hTX
        (t := T) le_rfl (by linarith) le_rfl (p i) x
    exact hrow ▸ h.entropy_lower i
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    le_rfl hflow hcar hn (p i)
  have hmono := hm (show (1 : ℝ) ∈ Ioc 0 (T - a) from ⟨by norm_num, by linarith⟩)
    (show T - a ∈ Ioc 0 (T - a) from ⟨by linarith, le_rfl⟩) (by linarith)
  simp only [sub_sub_cancel] at hmono
  exact hN'.trans hmono

/-- **The base rows are `(δᵢ, 1)`-static** (port of `centredBaseRowStatic`), scale-normalized at
`r = 1`: the row binder `static`, transported field by field. -/
theorem baseRow_static (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.BaseEntropy Y) (i : ℕ) :
    IsScaleNormalizedAlmostStatic (h.baseRow Y hent i).S (h.baseRow Y hent i).K
      (h.baseRow Y hent i).T (h.baseRow Y hent i).tolerance 1 (h.baseRow Y hent i).p := by
  have hs := h.static i
  have hTX : s i ≤ (X i).time := by linarith [h.pole_after i]
  have hmeas : ∀ t ∈ Icc (splittingStart (s i) (δ i) 1) (splittingEnd (s i) (δ i) 1),
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (s i) (p i) t =
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (s i) (p i) t := by
    intro t ht
    have hlt : t < s i := by
      have h2 := ht.2
      simp only [splittingEnd, one_pow, mul_one] at h2
      linarith [h.tol_pos i]
    exact (X i).atRegularPole_conjugateKernelMeasure_eq _ (s i) (h.baseLt i)
      (h.baseSlab i) (h.kernel_start i) hTX ht.1 hlt (p i)
  refine ⟨hs.epsilon_pos, hs.epsilon_lt_one, hs.radius_pos, subset_rfl, ?_, ?_,
    hs.scalar_lower⟩
  · change staticRicciEnergy (X i).data.S.base.metric (h.basePole i).kernel (s i) (δ i) 1
      (p i) ≤ ENNReal.ofReal (δ i)
    have heq : staticRicciEnergy (X i).data.S.base.metric (h.basePole i).kernel (s i)
        (δ i) 1 (p i) =
        staticRicciEnergy (X i).data.S.base.metric (X i).kernel (s i) (δ i) 1 (p i) := by
      unfold staticRicciEnergy
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp only [hmeas t ht]
    rw [heq]
    exact hs.ricci_energy
  · intro t ht
    change 1 ^ 2 * (∫ x, metricScalarAt ((X i).data.S.base.metric t) x
      ∂conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (s i) (p i) t)
      ≤ δ i
    rw [hmeas t ht]
    exact hs.scalar_upper t ht

/-! ## Row identification of the base slab (port of `centredBaseRowSlabIdentification`) -/

theorem baseRow_shiftStart_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y' : ℝ)
    (hent' : h.BaseEntropy Y') (i : ℕ) :
    (h.baseRow Y' hent' i).shiftStart = -(δ i)⁻¹ := by
  change splittingStart 0 (δ i) 1 = _
  simp only [splittingStart, one_pow, mul_one]
  ring

/-- On `[sᵢ - δᵢ⁻¹, sᵢ]` the forward and base regular-slab kernels have the same conjugate
kernel measures. -/
theorem pole_base_conjugateKernelMeasure_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (i : ℕ) {u v : ℝ} (hv : splittingStart (s i) (δ i) 1 ≤ v) (hvu : v ≤ u) (hu : u ≤ s i)
    (q : (X i).data.M) :
    conjugateKernelMeasure (X i).data.S.base.metric (h.pastPoleSource i).kernel u q v =
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel u q v := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · exact (conjugateKernelMeasure_self _ _ _ _).trans (conjugateKernelMeasure_self _ _ _ _).symm
  · have hT₁ : s i + 1 / 2 ≤ (X i).time := by linarith [h.pole_after i]
    have hT₂ : s i ≤ (X i).time := by linarith [h.pole_after i]
    refine conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' => ?_
    exact ((X i).atRegularPole_kernel_eq _ _ (h.pastStartLt i) (h.pastSlab i)
      (h.kernel_start i) hT₁ hv hlt (by linarith) q y').trans
      ((X i).atRegularPole_kernel_eq _ _ (h.baseLt i) (h.baseSlab i) (h.kernel_start i) hT₂ hv
        hlt hu q y').symm

/-- The shifted forward and base rows have the same conjugate kernel measures at corresponding
times `t ↦ t + 1/2`, for forward times in `[shiftStart, -1/2]`. -/
theorem shift_conjugateKernelMeasure_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D)
    (Y : ℝ) (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ)
    {u v u' v' : ℝ} (hv : (h.pastLimitRow Y hent i).shiftStart ≤ v) (hvu : v ≤ u)
    (hu : u ≤ -1 / 2) (hu' : u' = u + 1 / 2) (hv' : v' = v + 1 / 2) (q : (X i).data.M) :
    conjugateKernelMeasure (h.pastLimitRow Y hent i).shiftMetric
        (h.pastLimitRow Y hent i).shiftKernel u q v =
      conjugateKernelMeasure (h.baseRow Y' hent' i).shiftMetric
        (h.baseRow Y' hent' i).shiftKernel u' q v' := by
  subst hu' hv'
  have hc : ∀ a b : ℝ, (1 : ℝ) * (a + b - a) = b := fun a b => by ring
  have h1 := conjugateKernelMeasure_rescaled (X i).data.S.base.metric
    (h.pastPoleSource i).kernel one_pos (s i + 1 / 2) (s i + 1 / 2 + u) (s i + 1 / 2 + v) q
  have h2 := conjugateKernelMeasure_rescaled (X i).data.S.base.metric (h.basePole i).kernel
    one_pos (s i) (s i + (u + 1 / 2)) (s i + (v + 1 / 2)) q
  simp only [hc] at h1 h2
  refine (h1.trans ?_).trans h2.symm
  have hs := h.pastLimitRow_shiftStart Y hent i
  rw [show s i + (u + 1 / 2) = s i + 1 / 2 + u by ring,
    show s i + (v + 1 / 2) = s i + 1 / 2 + v by ring]
  refine h.pole_base_conjugateKernelMeasure_eq i ?_ (by linarith) (by linarith) q
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- The shifted forward metric at `t` is the shifted base metric at `t + 1/2`. -/
theorem shiftMetric_eq (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ) (t : ℝ) :
    (h.pastLimitRow Y hent i).shiftMetric t =
      (h.baseRow Y' hent' i).shiftMetric ((t - -1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2) := by
  change Pseudolocality.rescaledMetricFamily (X i).data.S.base.metric 1 one_pos (s i + 1 / 2) t =
    Pseudolocality.rescaledMetricFamily (X i).data.S.base.metric 1 one_pos (s i) _
  unfold Pseudolocality.rescaledMetricFamily
  rw [preTime_one_half, div_one, div_one, add_assoc, add_comm (1 / 2 : ℝ) t]

/-- **Child (b), Gen** (port of `centredBaseRowSlabIdentification`): the forward slab pair
re-pointed at `(pᵢ, sᵢ)` is isometric, at every one of its times, to the base slab pair on
`[sᵢ - δᵢ⁻¹, sᵢ)` shifted by `-1/2`. -/
theorem slabIdentification (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ)
    (x : (h.pastLimitRow Y hent i).slabPair.flow.SpaceTime)
    (hxt : (x.time : ℝ) = -1 / 2) (hxp : Subtype.val x.point = p i) :
    ((h.pastLimitRow Y hent i).slabPair.repointed x.time x.point).IsAEIsometricOn
      (((h.baseRow Y' hent' i).slabPair.restrict
        (Ico_subset_Icc_self : Ico (h.baseRow Y' hent' i).shiftStart 0 ⊆
          Icc (h.baseRow Y' hent' i).shiftStart 0)).parabolicRescale 1 (-1 / 2))
      ((h.pastLimitRow Y hent i).slabPair.repointed x.time x.point).times := by
  have ha : (h.pastLimitRow Y hent i).shiftStart =
      (h.baseRow Y' hent' i).shiftStart + -1 / 2 := by
    rw [h.pastLimitRow_shiftStart, h.baseRow_shiftStart_eq]
    ring
  exact RowSlabShift.isAEIsometricOn_repointed_shift (M := (X i).data.M) (t₀ := -1 / 2)
    (h.pastLimitRow Y hent i).shift_isRicciFlowOn
    (h.pastLimitRow Y hent i).shift_isEvolvingHeatKernelOn
    (h.baseRow Y' hent' i).shift_isRicciFlowOn (h.baseRow Y' hent' i).shift_isEvolvingHeatKernelOn
    (h.pastLimitRow Y hent i).isGreatest_slab (h.baseRow Y' hent' i).isGreatest_slab _ (p i)
    (by norm_num) ha (h.shiftMetric_eq Y hent Y' hent' i)
    (fun v w hv hvw hw q => h.shift_conjugateKernelMeasure_eq Y hent Y' hent' i hv hvw hw
      (preTime_one_half w) (preTime_one_half v) q)
    x.time x.point hxt hxp

/-! ## Transport of the base-row convergence (port of `centredBaseRowTransport`) -/

section Transport
open Bamler.MetricFlow RowTransport

/-- **Child (c), Gen** (port of `centredBaseRowTransport`): `Q = R'_{< 0}` shifted by `-1/2`
is a limit of the re-pointed forward rows along `κ ∘ κ'`, and is flow isometric over `t < -1/2`
to `R'_{< 0}` shifted. -/
theorem transport (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (κ : ℕ → ℕ)
    (q : R.flow.SpaceTime) (hq : (q.time : ℝ) = -1 / 2)
    (xs : ∀ m, (h.pastLimitRow Y hent (φ (κ m))).slabPair.flow.SpaceTime)
    (hxs : ∀ m, ((xs m).time : ℝ) = -1 / 2 ∧ Subtype.val (xs m).point = p (φ (κ m)))
    (κ' : ℕ → ℕ) (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C' : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
      (Iic (0 : ℝ)))
    (hlim' : IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C') :
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)),
      Q.times = Iic (0 : ℝ) ∩ Iio (q.time : ℝ) ∧ (∃ H : ℝ≥0, Q.flow.IsHConcentrated H) ∧
      Q.flow.IsFutureContinuous ∧
      (∃ (A'' : Set ℝ) (C'' : MetricFlow.Correspondence.{u, u}
          (fun o => (withLimit (centredRepointedFamily (h.pastLimitRow Y hent) φ R κ q xs κ')
            Q o).flow) A''),
        ConvergesWithinOnCompacts
          (withLimit (centredRepointedFamily (h.pastLimitRow Y hent) φ R κ q xs κ') Q) C'' ∅) ∧
      ∀ hW : baseChangeTimes ⊆ Q.times,
        Nonempty (MetricFlow.FlowIsometry (Q.flow.restrict hW)
          ((R'.flow.restrict ((Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0).trans
            hlim'.2.1.symm.subset)).parabolicRescale 1 (-1 / 2))) := by
  have hR' : R'.times = Iic 0 := hlim'.2.1
  have hb := fun m => h.slabIdentification Y hent Y' hent' (φ (κ (κ' m)))
    (xs (κ' m)) (hxs (κ' m)).1 (hxs (κ' m)).2
  let eF : ∀ o, AEIsometry
      (withLimit (centredRepointedFamily (h.pastLimitRow Y hent) φ R κ q xs κ')
        (shiftedPast R' (q.time : ℝ) hq) o)
      ((limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).parabolicRescale 1
        (-1 / 2)) :=
    fun o => match o with
    | none => shiftedPastAEIsometry R' (q.time : ℝ) hq
    | some m => (hb m).choose.trans (restrictRescaleAEIsometry _ Ico_subset_Icc_self
        (volume_times_diff_inter _ (fun _ ht => ht.2) (fun _ ht h2 => ⟨ht.1, h2⟩)) (-1 / 2))
  have hK : ∀ t ∈ (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)), t - -1 / 2 ∈ Iic (0 : ℝ) := by
    rintro t ⟨-, ht⟩
    rw [mem_Iio, hq] at ht
    rw [mem_Iic]
    linarith
  have hKn : ∀ m : ℕ, ∀ t ∈ (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)),
      t - -1 / 2 ∈ Icc (h.baseRow Y' hent' (φ (κ (κ' m)))).shiftStart 0 →
      t ∈ Icc (h.pastLimitRow Y hent (φ (κ (κ' m)))).shiftStart 0 ∩
        Iio ((xs (κ' m)).time : ℝ) := by
    rintro m t ⟨-, ht⟩ ⟨hs1, hs2⟩
    rw [mem_Iio, hq] at ht
    have hsf : (h.pastLimitRow Y hent (φ (κ (κ' m)))).shiftStart =
        (h.baseRow Y' hent' (φ (κ (κ' m)))).shiftStart - 1 / 2 := by
      rw [h.pastLimitRow_shiftStart, h.baseRow_shiftStart_eq]
      ring
    refine ⟨⟨by rw [hsf]; linarith, by linarith⟩, ?_⟩
    rw [mem_Iio, (hxs (κ' m)).1]
    exact ht
  exact ⟨shiftedPast R' (q.time : ℝ) hq, shiftedPast_times R' _ hq hR',
    ⟨_, shiftedPast_isHConcentrated R' _ hq (hlim'.2.2.2.1 (Iic 0) subset_rfl).concentrated⟩,
    shiftedPast_isFutureContinuous R' _ hq hlim'.2.2.1,
    ⟨_, _, convergesWithinOnCompacts_shift_transport hlim'.2.2.2.2.2.2.2 (-1 / 2) _ eF hK hKn⟩,
    fun hW => shiftedPast_flowIsometry R' _ hq hR' hW⟩

end Transport

/-! ## The base change (ports of K1 and of `centredLimitBaseChangeRicci_of_children`) -/

/-- **K1, Gen** (port of `centredBaseChangeFlowIsometry_of_children`): `R_{< -1/2}` and
`R'_{< 0}` are flow isometric with the time shift `+1/2`. -/
theorem baseChangeFlowIsometry (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
    (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times)
    (hpts : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun m => p (φ (κ m)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)))
    (κ' : ℕ → ℕ) (hκ' : StrictMono κ') (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C' : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
      (Iic (0 : ℝ)))
    (hlim' : IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C') :
    Nonempty (BaseChangeIso R R' hlim.2.1 hlim'.2.1) := by
  obtain ⟨xs, hxs, hpt⟩ := hpts
  have hH := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hleft : ∃ t : ℝ, t < -1 / 2 ∧ Ioo t (-1 / 2 : ℝ) ⊆ R.times :=
    ⟨-1, by norm_num, fun t ht => by
      rw [hlim.2.1]
      exact mem_Iic.mpr (by linarith [ht.2])⟩
  have hBP := ((hlim.2.2.2.2.2.2.2).comp_strictMono hκ).repointed ordConnected_Iic hH _ _ hpt
    hleft
  have hBP' := hBP.comp_strictMono hκ'
  obtain ⟨Q, hQt, ⟨HQ, hHQ⟩, hQc, ⟨A'', C'', hconv⟩, hiso⟩ :=
    h.transport Y hent Y' hent' φ R κ (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) rfl xs hxs κ' R' C'
      hlim'
  obtain ⟨eiso, -⟩ := hBP'.isAEIsometricOn_withLimit
    (ordConnected_Iic.inter ordConnected_Iio) hconv
  have hWP : baseChangeTimes ⊆ R.times := baseChangeTimes_subset.trans hlim.2.1.symm.subset
  have hWQ : baseChangeTimes ⊆ Q.times := by
    intro t ht
    have ht' : t < -1 / 2 := mem_baseChangeTimes_iff.mp ht
    rw [hQt]
    exact ⟨mem_Iic.mpr (by linarith), ht'⟩
  have hSe : baseChangeTimes ∩ eiso.times ⊆ eiso.times := inter_subset_right
  have hsub : baseChangeTimes \ (baseChangeTimes ∩ eiso.times) ⊆
      (R.times ∩ Iio (-1 / 2 : ℝ)) \ eiso.times := by
    intro t ht
    have ht' : t < -1 / 2 := mem_baseChangeTimes_iff.mp ht.1
    exact ⟨⟨hWP ht.1, ht'⟩, fun he => ht.2 ⟨ht.1, he⟩⟩
  have hnull : volume (baseChangeTimes \ (baseChangeTimes ∩ eiso.times)) = 0 :=
    measure_mono_null hsub eiso.null_left
  obtain ⟨ψ⟩ := exists_flowIsometry_restrict_open R Q hH hHQ
    (by rw [baseChangeTimes_eq]; exact isOpen_Iio) hWP hWQ inter_subset_left hnull
    (fun _ _ => hlim.2.2.1 _) (fun _ _ => hQc _) (eiso.iso.restrict hSe)
  obtain ⟨χ⟩ := hiso hWQ
  exact ⟨ψ.trans χ⟩

/-- **The base-change Ricci flatness, Gen** (port of `centredLimitBaseChangeRicci_of_children`
with K1 Gen, K2 `centredRegularRicciTransport` and K3 `limitRowChartTimesNontrivial`). -/
theorem baseChangeRicci (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
    (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times)
    (hconv : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun m => p (φ (κ m)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)))
    (κ' : ℕ → ℕ) (hκ' : StrictMono κ') (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C' : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
      (Iic (0 : ℝ)))
    (hlim' : IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C')
    (hR' : ∀ (c' : R'.flow.RegularChart) (s' : ℝ) (hs' : s' ∈ c'.times) (q' : c'.Carrier),
      s' < 0 → c'.toSpaceTime (q', ⟨s', hs'⟩) ∈ R'.flow.regularPart →
      metricRicciAt (c'.metric s') q' = 0)
    (c : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c.times) (ht' : t < -1 / 2) (q : c.Carrier) :
    metricRicciAt (c.metric t) q = 0 := by
  obtain ⟨Ψ⟩ := h.baseChangeFlowIsometry Y hent Y' hent' φ R C hlim κ hκ c₀ q₀ hq₀ hconv κ'
    hκ' R' C' hlim'
  have hreg := centredRegularRicciTransport R R' hlim.2.1 hlim'.2.1 Ψ hR'
  obtain ⟨t₂, ht₂, ht₂t⟩ := limitRowChartTimesNontrivial Y (h.pastLimitRow Y hent) φ R C hlim c
    t ht (by linarith) ⟨q⟩
  exact regularChart_ricci_eq_zero_of_interior c ht ht₂ ht₂t ht'
    (fun σ hσ hσb q' => hreg c σ (interior_subset hσ) q' hσb
      (regularChart_toSpaceTime_mem_regularPart_of_interior c q' hσ (interior_subset hσ))) q

end CentredSplitRowsGen

/-! ## The assembly -/

/-- **`CentredLimitPastRicciFlatStatementGen` over the Claim** (port of
`centredLimitPastRicciFlat_of_children_closed`). The Claim gives `κ₁` and `x∞`. Compactness
(`limitRowSubseqSlabLimit`) gives a limit `R'` of the base rows along `(φ ∘ κ₁) ∘ κ₂`. The base
rows are static (`baseRow_static`, converted by `isScaleNormalizedAlmostStatic_one_iff`), so
their Ricci energy vanishes; Theorem 15.60 (1), with the Setting
`IsLimitRowSlabLimit.exists_setting_restrict`, makes `R'` Ricci flat at regular chart points of
negative time; the base change moves this to `R`. -/
theorem centredLimitPastRicciFlatGen_of_claim {n : ℕ}
    (hclaim : CentredLimitCentreClaimStatementGen.{u} E n) :
    CentredLimitPastRicciFlatStatementGen.{u} E n := by
  intro _ hdim hn _ A X y s p B δ D h Y hent φ R C hlim c t ht ht'
  obtain ⟨κ₁, hκ₁, c₀, q₀, hq₀, -, -, hconv⟩ :=
    hclaim hdim hn A X y s p B δ D h Y hent φ R C hlim
  have hent' : h.BaseEntropy A := h.baseEntropy
  have htol' := h.baseRow_tolerance_tendsto A hent'
  obtain ⟨κ₂, hκ₂, R', C', hlim'⟩ :=
    limitRowSubseqSlabLimit A (h.baseRow A hent') htol' (φ ∘ κ₁) (hlim.1.comp hκ₁)
  have hB : Thm1560RicciEnergyVanishes (h.baseRow A hent') :=
    thm1560RicciEnergyVanishes_of_static htol' fun i =>
      (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1 (h.baseRow_static A hent' i)
  have hRic : Thm1560RicciFlatStatement.{u} E :=
    thm1560RicciFlat_of_localCharts_closed limitRowLocalChartsAlong_glue
  refine fun q => h.baseChangeRicci Y hent A hent' φ R C hlim κ₁ hκ₁ c₀ q₀ hq₀ hconv κ₂ hκ₂ R'
    C' hlim' ?_ c t ht ht' q
  intro c' s' hs'' q' hneg hreg
  obtain ⟨N, hN⟩ := hlim'.exists_setting_restrict htol' (s' - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  exact hRic A (h.baseRow A hent') htol' hB ((φ ∘ κ₁) ∘ κ₂) R' C' hlim' (s' - 1) N hlt hS
    c' s' hs'' q' ⟨hreg, (show s' - 1 < s' by linarith), (show s' < 0 from hneg)⟩

end RicciFlow.Bamler.Structure
