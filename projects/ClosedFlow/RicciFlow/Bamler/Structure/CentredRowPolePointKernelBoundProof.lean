/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowPoleKernelBoundChildren
import RicciFlow.Bamler.Structure.LimitToRowKernelWasserstein
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.MetricFlow.SupportParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.PairTerminalPointConvergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Child (α2a), the row pole-kernel bound at one point, over (α2c) and the generic transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Definition 6.10 and Theorem 9.31(c) (`Thm_smooth_convergence`).

`centredRowPolePointKernelBound_of_children` proves the frozen
`CentredRowPolePointKernelBoundStatement` (`CentredRowPoleKernelBoundChildren.lean`) over two
named children, both proved here or in `LimitToRowKernelWasserstein.lean`:

* (α2c) `CentredRowPoleConvergesStatement` (**proved**, `centredRowPoleConverges`): along any
  `𝔽`-limit `(φ, R, C)` of limit rows, the poles `(pᵢ, 0)` of the slab pairs converge within
  `C` to the point of the time-`0` slice of `R` (pair convergence and singleton terminal slices,
  `ConvergesWithinOnCompacts.pointConvergesWithin_of_singleton_terminal`);
* `LimitToRowKernelWassersteinStatement` (**proved**, `limitToRowKernelWasserstein_le`): a limit
  `W₁` bound passes back to the rows (Definition 6.10, kernel form).

The row transfer `centredRowSlab_wassersteinOnePrimal_eq` (proved) identifies the slab-pair cost
with the Riemannian `W₁` of the supplied kernels of `X_{φ i}` (support inclusion, the original
metric-flow rows, the translation by `Tᵢ` and `atRegularPole_kernel_eq`).
`centredRowPolePointKernelBound` is the closed form.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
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

/-! ## (α2c) The poles converge within `C` -/

variable (E) in
/-- **Child (α2c): the slab poles converge within `C` to the time-`0` point.** Bamler II,
Definition 6.10, for any `𝔽`-limit `(φ, R, C)` of limit rows (`IsLimitRowSlabLimit`): the
pole `(pᵢ, 0)` of the slab pair of `Z (φ i)` converges within `C` (reindexed along `id`, the
form of `LimitRowAlongPointsConverge`) to any point `o` of `R` at time `0`.

*Route.* All slab pairs and `R` have greatest time `0` with singleton slices there (the slab
pair is the support pair of the pole kernel; `R.HasSingletonSlice 0`), so pair convergence
gives point convergence of the terminal points
(`ConvergesWithinOnCompacts.pointConvergesWithin_of_singleton_terminal`). Size: about 60 lines.

*Refute note.* Not vacuous: `R.HasSingletonSlice 0` and the full support of the pair measures
make the time-`0` slice a single point, so `o` exists and is unique. -/
def CentredRowPoleConvergesStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 →
    LimitRowAlongPointsConverge C id (fun _ => 0) (fun n => (Z (φ n)).p) o

/-- **(α2c) proved.** -/
theorem centredRowPoleConverges : CentredRowPoleConvergesStatement.{u} E := by
  intro _ Y Z φ R C hZ o ho
  obtain ⟨⟨t0, ht0⟩, po⟩ := o
  change t0 = 0 at ho
  subst ho
  have hmem : ∀ n, (show (Z (φ n)).slabFlow.Slice ⟨0, (Z (φ n)).isGreatest_slab.1⟩ from
      (Z (φ n)).p) ∈ (((Z (φ n)).slabConjugate.probability ⟨0, (Z (φ n)).isGreatest_slab.1⟩ :
        Measure ((Z (φ n)).slabFlow.Slice ⟨0, (Z (φ n)).isGreatest_slab.1⟩))).support := by
    intro n
    have hd : (((Z (φ n)).slabConjugate.probability ⟨0, (Z (φ n)).isGreatest_slab.1⟩ :
        Measure ((Z (φ n)).slabFlow.Slice ⟨0, (Z (φ n)).isGreatest_slab.1⟩))) =
        Measure.dirac (show (Z (φ n)).slabFlow.Slice ⟨0, (Z (φ n)).isGreatest_slab.1⟩ from
          (Z (φ n)).p) :=
      MetricFlow.conjugateHeatKernelOfGreatest_probability_self _ _ _
    rw [hd, Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos
  let xs : ∀ n, (limitRowFamily Z φ R (some (id n))).flow.SpaceTime := fun n =>
    ⟨⟨0, (Z (φ n)).isGreatest_slab.1⟩, Subtype.mk (Z (φ n)).p (hmem n)⟩
  refine ⟨xs, fun n => ⟨rfl, rfl⟩, ?_⟩
  have hT : ∀ o : Option ℕ, IsGreatest (limitRowFamily Z φ R (o.map id)).times 0 := by
    intro o
    cases o with
    | none =>
      change IsGreatest R.times 0
      rw [hZ.2.1]
      exact isGreatest_Iic
    | some n => exact (Z (φ n)).isGreatest_slab
  have hsub : ∀ o : Option ℕ, Subsingleton
      ((limitRowFamily Z φ R (o.map id)).flow.Slice ⟨0, (hT o).1⟩) := by
    intro o
    cases o with
    | none =>
      obtain ⟨_, hs⟩ := hZ.2.2.2.2.1
      exact hs
    | some n =>
      obtain ⟨_, hs⟩ :=
        MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
          (F := (Z (φ n)).slabFlow) (Z (φ n)).isGreatest_slab
          (show (Z (φ n)).slabFlow.Slice ⟨0, (Z (φ n)).isGreatest_slab.1⟩ from (Z (φ n)).p)
      exact hs
  have hconv : ConvergesWithinOnCompacts (fun o => limitRowFamily Z φ R (o.map id))
      (C.reindex (Option.map id)) ∅ := by
    have key : ∀ f : Option ℕ → Option ℕ, f = id →
        ConvergesWithinOnCompacts (fun o => limitRowFamily Z φ R (f o)) (C.reindex f) ∅ := by
      rintro f rfl
      exact hZ.2.2.2.2.2.2.2
    exact key _ Option.map_id
  let x : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map id)).flow.Slice ⟨0, (hT o).1⟩ := fun o =>
    match o with
    | none => po
    | some n => (xs n).point
  have h1 := MetricFlowPair.ConvergesWithinOnCompacts.pointConvergesWithin_of_singleton_terminal
    hconv hT hsub x
  refine (pointConvergesWithin_congr
    (X := fun o : Option ℕ => (⟨⟨0, (hT o).1⟩, x o⟩ :
      (limitRowFamily Z φ R (o.map id)).flow.SpaceTime))
    (Y := extend (P := fun o => limitRowFamily Z φ R (o.map id)) ⟨⟨0, ht0⟩, po⟩ xs)
    ?_ ∅).1 h1
  funext o
  cases o <;> rfl

/-! ## The row transfer -/

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

/-- **The slab cost is the supplied Riemannian `W₁`.** For the limit row `Z = h.limitRow Y hent j`,
a slab time `τ` strictly before the times of two slab points `q₁, q₂`, the slab-pair `W₁` of
their kernels at `τ` is the `g(Tⱼ + τ)`-Wasserstein distance of the supplied kernels of `X j`
from `(q₁, Tⱼ + t(q₁))` and `(q₂, Tⱼ + t(q₂))` (support inclusion, original metric-flow rows,
translation by `Tⱼ`, `atRegularPole_kernel_eq`). -/
theorem centredRowSlab_wassersteinOnePrimal_eq [NeZero (Module.finrank ℝ E)]
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y) (j : ℕ)
    (τ : (h.limitRow Y hent j).slabPair.times)
    (q₁ q₂ : (h.limitRow Y hent j).slabPair.flow.SpaceTime)
    (hτ₁ : (τ : ℝ) < q₁.time) (hτ₂ : (τ : ℝ) < q₂.time) (h₁ : τ ≤ q₁.time)
    (h₂ : τ ≤ q₂.time) (x₁ x₂ : (X j).data.M) (hx₁ : Subtype.val q₁.point = x₁)
    (hx₂ : Subtype.val q₂.point = x₂) (s u₁ u₂ : ℝ) (hs : s = (h.limitRow Y hent j).T + τ)
    (hu₁ : u₁ = (h.limitRow Y hent j).T + q₁.time)
    (hu₂ : u₂ = (h.limitRow Y hent j).T + q₂.time)
    (has : (X j).kernelStart ≤ s) (k₁ : s ≤ u₁) (k₂ : u₁ ≤ (X j).time) (k₃ : s ≤ u₂)
    (k₄ : u₂ ≤ (X j).time) :
    wassersteinOnePrimal
        ((h.limitRow Y hent j).slabPair.flow.kernelProbability τ q₁.time h₁ q₁.point)
        ((h.limitRow Y hent j).slabPair.flow.kernelProbability τ q₂.time h₂ q₂.point) =
      riemannianWassersteinOne ((X j).data.S.base.metric s)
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
  subst hx₁ hx₂ hs hu₁ hu₂
  have hT : (h.limitRow Y hent j).T = (z j).time + 1 / 2 := rfl
  have hst := h.limitRow_shiftStart Y hent j
  have hinv := h.inv_ge j
  have hτ0 : (h.limitRow Y hent j).shiftStart ≤ (τ : ℝ) := τ.2.1
  have ht₁ : (t₁ : ℝ) ≤ 0 := t₁.2.2
  have ht₂ : (t₂ : ℝ) ≤ 0 := t₂.2.2
  have hzX : (z j).time + 1 / 2 ≤ (X j).time := by linarith [h.time j]
  have ha : splittingStart (z j).time (δ j) 1 ≤ (h.limitRow Y hent j).T + τ := by
    rw [hT]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  refine (ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel
    (h.limitRow Y hent j).slabConjugate τ t₁ t₂ h₁ h₂ q₁ q₂).trans ?_
  have e2 := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc
    (h.limitRow Y hent j).shift_isRicciFlowOn (h.limitRow Y hent j).shift_isEvolvingHeatKernelOn
    (h.limitRow Y hent j).shiftStart_lt subset_rfl τ t₁ t₂ hτ0 h₁ h₂ ht₁ ht₂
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
      conjugateKernelMeasure (h.limitRow Y hent j).shiftMetric
          (h.limitRow Y hent j).shiftKernel t q τ =
        conjugateKernelMeasure (X j).data.S.base.metric (X j).kernel
          ((h.limitRow Y hent j).T + t) q ((h.limitRow Y hent j).T + τ) := by
    intro t hτt ht0 q
    rw [LimitRow.shift_conjugateKernelMeasure_gen]
    exact conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' =>
      (X j).atRegularPole_kernel_eq _ _ (h.start_lt j) (h.slab j) (h.kernelStart j) hzX ha
        (by linarith) (by rw [hT]; linarith) q y'
  refine key _ _ _ _ _ _ ?_ (hmeas t₁ hτ₁ ht₁ _) (hmeas t₂ hτ₂ ht₂ _)
  rw [LimitRow.shiftMetric_apply]
  rfl

end CentredPastRows

/-! ## (α2a) -/

/-- **`CentredRowPolePointKernelBoundStatement` (α2a) over (α2c) and the generic transfer.**
The poles converge within `C` to the time-`0` point `o` (α2c) and `Dg.map i x` to `x`
(`Dg.point_tendsto`); the generic transfer at the limit times `-1 < r` gives, eventually, slab
cost `≤ Λ₁ + 1/2` at the slab time `-1`, which is the supplied row cost at
`zᵢ - 1/2 = Tᵢ - 1` (`centredRowSlab_wassersteinOnePrimal_eq`). -/
theorem centredRowPolePointKernelBound_of_children
    (hc : CentredRowPoleConvergesStatement.{u} E)
    (hw : LimitToRowKernelWassersteinStatement.{u, u}) :
    CentredRowPolePointKernelBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg S hSc
    hSsub r Λ₁ hr1 hrS hΛ₁ x hx
  obtain ⟨hxw, -⟩ := hSsub hx
  have hrx : r < x.time := hrS x hx
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (R.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (R.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : R.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  obtain ⟨xs, hxs, hxsc⟩ := hc Y (h.limitRow Y hent) φ R C hlim o rfl
  have hshift : ∀ k, (h.limitRow Y hent (φ k)).shiftStart ≤ -1 := by
    intro k
    rw [h.limitRow_shiftStart Y hent (φ k)]
    linarith [h.inv_ge (φ k)]
  obtain ⟨xs', hxs', hxsc'⟩ := Dg.point_tendsto x (hSsub hx) (fun _ => (x.time : ℝ))
    tendsto_const_nhds fun k => ⟨(hshift k).trans hxw.1.le, hxw.2⟩
  have hsR : (-1 : ℝ) ∈ R.times := by
    rw [hlim.2.1]
    norm_num
  have hro : r < o.time := show (r : ℝ) < 0 from (show (r : ℝ) < x.time from hrx).trans hxw.2
  have hord : (limitRowFamily (h.limitRow Y hent) φ R (none.map id)).times.OrdConnected := by
    rw [show (limitRowFamily (h.limitRow Y hent) φ R (none.map id)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  have hev := hw (C.reindex (Option.map id)) (fun t => hlim.2.2.2.2.2.1 t)
    (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x xs xs' hxsc hxsc' ⟨-1, hsR⟩ r hro hrx
    (show (-1 : ℝ) < r from hr1) (Λ₁ : ℝ≥0∞) (ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.2 (by norm_num)) (hΛ₁ o rfl x hx hro.le hrx.le)
  filter_upwards [hev] with i hi
  intro s t hs ht has h₁ h₂ h₃ h₄
  have hτm : (-1 : ℝ) ∈ (h.limitRow Y hent (φ i)).slabPair.times :=
    ⟨hshift i, by norm_num⟩
  have hx0 : ((xs i).time : ℝ) = 0 := (hxs i).1
  have hxt : ((xs' i).time : ℝ) = x.time := (hxs' i).1
  have hτ₁ : (-1 : ℝ) < (xs i).time := by rw [hx0]; norm_num
  have hτ₂ : (-1 : ℝ) < (xs' i).time := by rw [hxt]; exact hxw.1
  have hb := hi ⟨-1, hτm⟩ le_rfl hτ₁.le hτ₂.le
  have heq := CentredPastRows.centredRowSlab_wassersteinOnePrimal_eq h Y hent (φ i) ⟨-1, hτm⟩
    (xs i) (xs' i) hτ₁ hτ₂ hτ₁.le hτ₂.le (p (φ i)) (Dg.map i x) (hxs i).2 (hxs' i).2 s
    ((z (φ i)).time + 1 / 2) t
    (by rw [hs]; change _ = (z (φ i)).time + 1 / 2 + -1; ring)
    (by rw [hx0, add_zero]) (by rw [ht, hxt]) has h₁ h₂ h₃ h₄
  rw [← heq]
  have hfin : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [← hfin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hb

/-- **`CentredRowPolePointKernelBoundStatement` (α2a), closed.** -/
theorem centredRowPolePointKernelBound : CentredRowPolePointKernelBoundStatement.{u} E :=
  centredRowPolePointKernelBound_of_children centredRowPoleConverges
    limitToRowKernelWasserstein_le

end RicciFlow.Bamler.Structure
