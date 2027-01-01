/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitDenseReachProof
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupChildren
import RicciFlow.Bamler.Structure.CentredBaseRowSlabIdentificationProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.MetricFlow.SupportParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.MetricFlow.Transport

/-! # Child 7a-1a(i)(b), the reach bound, over a limit-to-row `W₁` transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Definition 6.10 (convergence of points within a correspondence).

`centredLimitSplitReachBound_of_transfer` proves the frozen
`CentredLimitSplitReachBoundStatement` (`CentredLimitSplitDenseReachProof.lean`) over:

* (a) `CentredLimitRowKernelTransferStatement` (**open**): if two row sequences converge
  within `C` at the constant shifted time `s` to limit points whose limit kernels are
  `W₁`-within `d` at every earlier time, then for every `u < s` and `ε > 0`, eventually the
  slab kernels of the rows at the shifted time `u` are `W₁`-within `d + ε`. This is the
  limit-to-row direction of `limitKernelWasserstein_le_of_pointConvergesWithin`; its generic
  form is being written by a sibling (`LimitToRowKernelWasserstein.lean`), so it is frozen here
  under our own name in the limit-row form, with the row binder `h`, and not proved twice;
* (b) `CentredPastRows.slab_wasserstein_eq_rb` (**proved here**): the slab-pair `W₁` of two
  slab kernels is the `W₁` of the supplied kernel of `X i` at the untranslated times
  (support inclusion, `metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq`, translation
  `shift_conjugateKernelMeasure_gen`, and `atRegularPole_kernel_eq`).

The assembly: the limit kernels of `x` and `c₀(q₀, -1/2)` (same time `-1/2`,
`centredLimitPointsConverge_time_eq_rb`) are `W₁`-within their slice distance `d`
(`wassersteinOnePrimal_kernel_le_edist`); (a) at `u = -1` (row time `zᵢ - 1/2`) and (b) put
`(r n, zᵢ)` in `P*(pᵢ, zᵢ; d + 2, -1/2, 1/2)` of the supplied kernel, and the proved
`ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf` bounds the coordinates once `δᵢ` is
small (`StrictMono (φ ∘ κ)`).

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay`.
-/

set_option autoImplicit false
noncomputable section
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
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open child (a) -/

variable (E) in
/-- **Child (a), open: limit-to-row `W₁` transfer at an earlier shifted time.**
Bamler II, Definition 6.10, in the setting of `CentredLimitSplitReachBoundStatement`. If the row
points `x n`, `x' n` (shifted time `s`) converge within `C` along `κ` to `q`, `q'`, and the limit
kernels of `q`, `q'` are `W₁`-within `d` at every earlier time, then for `u < s` and `ε > 0`,
eventually the slab kernels at the shifted time `u` of (any slab space-time points over) `x n`
and `x' n` are `W₁`-within `d + ε`.

*Route.* `t(q) = t(q') = s`. In the kernel form of Definition 6.10 (`pointConvergesWithin_iff`)
on `[s₀, b]`, `u < s₀ < b < s`, for large `n` the exceptional sets of both convergences miss a
time `rₙ ∈ [s₀, b]` (their volumes tend to `0`); at `rₙ` the embedded row kernels are
`ε/2`-close to the embedded limit kernels (complete separable ambient slices of `C`), and the
row embedding is isometric, so the row `W₁` at `rₙ` is `≤ d + ε`; row monotonicity
(`wassersteinOnePrimal_kernel_mono_of_terminal_times`) gives the bound at `u ≤ rₙ`. The template
is `limitKernelWasserstein_le_of_pointConvergesWithin`, run in the converse direction; the
generic statement is the sibling `LimitToRowKernelWassersteinStatement`.

*Refute note.* Not vacuous: static flat rows with identity correspondence, where both sides are
the same Euclidean heat-kernel distances. The slack `ε` absorbs the approximation. If `u` is not
a slab time of a row, there is no `v` and that row is unconstrained; only eventual statements
are made. Pointwise from a convergence, so it carries the row binder `h`. -/
def CentredLimitRowKernelTransferStatement : Prop :=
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
    ∀ (κ : ℕ → ℕ) (s u : ℝ) (x x' : ∀ n, (X (φ (κ n))).data.M) (q q' : R.flow.SpaceTime),
    CentredLimitPointsConverge C κ (fun _ => s) x q →
    CentredLimitPointsConverge C κ (fun _ => s) x' q' →
    ∀ d : ℝ≥0∞, (∀ (τ : R.times) (h₁ : τ < q.time) (h₂ : τ < q'.time),
      wassersteinOnePrimal (R.flow.kernelProbability τ q.time h₁.le q.point)
        (R.flow.kernelProbability τ q'.time h₂.le q'.point) ≤ d) →
    u < s → ∀ ε : ℝ≥0∞, 0 < ε →
    ∀ᶠ n in atTop, ∀ (a a' : (h.limitRow Y hent (φ (κ n))).slabPair.flow.SpaceTime),
      (a.time : ℝ) = s → Subtype.val a.point = x n →
      (a'.time : ℝ) = s → Subtype.val a'.point = x' n →
      ∀ (v : (h.limitRow Y hent (φ (κ n))).slabPair.times) (h₁ : v ≤ a.time)
        (h₂ : v ≤ a'.time), (v : ℝ) = u →
        wassersteinOnePrimal
          ((h.limitRow Y hent (φ (κ n))).slabPair.flow.kernelProbability v a.time h₁ a.point)
          ((h.limitRow Y hent (φ (κ n))).slabPair.flow.kernelProbability v a'.time h₂
            a'.point) ≤ d + ε

/-! ## Helpers -/

/-- A limit within `C` of row points at the constant shifted time `s` has time `s`. -/
theorem centredLimitPointsConverge_time_eq_rb [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (κ n))).M} {q : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => s) x q) : (q.time : ℝ) = s := by
  obtain ⟨xs, hxs, hc⟩ := hx
  obtain ⟨tw, pw⟩ := q
  have h1 := ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  change Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (tw : ℝ)) at h1
  have e1 : (fun n => ((xs n).time : ℝ)) = fun _ => s := funext fun n => (hxs n).1
  rw [e1] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  (h : CentredPastRows A X e y w T₀ L z p B δ D)

variable [NeZero (Module.finrank ℝ E)]

include h in
/-- On the regular slab the pole-source kernel has the supplied conjugate measures. -/
theorem poleSource_conjugateKernelMeasure_eq_rb (i : ℕ) {σ τ : ℝ}
    (hσ : splittingStart (z i).time (δ i) 1 ≤ σ) (hστ : σ ≤ τ)
    (hτ : τ ≤ (z i).time + 1 / 2) (q : (X i).data.M) :
    conjugateKernelMeasure (X i).data.S.base.metric (h.poleSource i).kernel τ q σ =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel τ q σ := by
  rcases eq_or_lt_of_le hστ with rfl | hlt
  · exact (conjugateKernelMeasure_self _ _ _ _).trans (conjugateKernelMeasure_self _ _ _ _).symm
  · refine conjugateKernelMeasure_eq_of_kernel_row_eq _ fun y' => ?_
    exact (X i).atRegularPole_kernel_eq _ _ (h.start_lt i) (h.slab i) (h.kernelStart i)
      (by linarith [h.time i]) hσ hlt hτ q y'

/-- **Child (b), proved: slab `W₁` is the supplied-kernel `W₁`.** For slab times `v ≤ t, t'`
of the limit row `i` and slab points `a`, `a'` over `q`, `q'`, the slab-pair `W₁` of their
kernels at `v` is the `W₁` (metric at `zᵢ + 1/2 + v`) of the supplied conjugate kernels of
`X i` based at `(q, zᵢ + 1/2 + t)`, `(q', zᵢ + 1/2 + t')`. -/
theorem slab_wasserstein_eq_rb (Y : ℝ) (hent : h.PoleEntropy Y) (i : ℕ)
    (v t t' : (h.limitRow Y hent i).slabPair.times) (h₁ : v ≤ t) (h₂ : v ≤ t')
    (a : (h.limitRow Y hent i).slabPair.flow.Slice t)
    (a' : (h.limitRow Y hent i).slabPair.flow.Slice t') {q q' : (X i).data.M}
    (hq : Subtype.val a = q) (hq' : Subtype.val a' = q')
    {s₀ t₀ t₀' : ℝ} (hs : s₀ = (z i).time + 1 / 2 + v) (ht : t₀ = (z i).time + 1 / 2 + t)
    (ht' : t₀' = (z i).time + 1 / 2 + t')
    (has : (X i).kernelStart ≤ s₀) (hst : s₀ ≤ t₀) (htb : t₀ ≤ (X i).time)
    (hst' : s₀ ≤ t₀') (htb' : t₀' ≤ (X i).time) :
    wassersteinOnePrimal ((h.limitRow Y hent i).slabPair.flow.kernelProbability v t h₁ a)
      ((h.limitRow Y hent i).slabPair.flow.kernelProbability v t' h₂ a') =
    riemannianWassersteinOne ((X i).data.S.base.metric s₀)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has hst
        htb q)
      (conjugateKernelProbability (X i).data.S.base.metric (X i).kernel (X i).isKernel has hst'
        htb' q') := by
  subst hq hq' hs ht ht'
  have hvI : (v : ℝ) ∈ Icc (h.limitRow Y hent i).shiftStart 0 := v.2
  have htI : (t : ℝ) ∈ Icc (h.limitRow Y hent i).shiftStart 0 := t.2
  have htI' : (t' : ℝ) ∈ Icc (h.limitRow Y hent i).shiftStart 0 := t'.2
  have e1 := ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel
    (h.limitRow Y hent i).slabConjugate v t t' h₁ h₂ a a'
  have e2 := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc
    (h.limitRow Y hent i).shift_isRicciFlowOn (h.limitRow Y hent i).shift_isEvolvingHeatKernelOn
    (h.limitRow Y hent i).shiftStart_lt subset_rfl v t t' hvI.1 h₁ h₂ htI.2 htI'.2 a.val a'.val
  dsimp only at e2
  refine e1.trans (e2.trans ?_)
  have key : ∀ (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, E) (X i).data.M)
      (μ μ' ν ν' : ProbabilityMeasure (X i).data.M), g₁ = g₂ → μ = μ' → ν = ν' →
      riemannianWassersteinOne g₁ μ ν = riemannianWassersteinOne g₂ μ' ν' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  have hv : (h.limitRow Y hent i).shiftStart ≤ (v : ℝ) := hvI.1
  have hs0 := h.limitRow_shiftStart_eq Y hent i
  have hss : splittingStart (z i).time (δ i) 1 = (z i).time - (δ i)⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hσ : splittingStart (z i).time (δ i) 1 ≤ (z i).time + 1 / 2 + v := by
    rw [hss]; linarith
  have hvt : (v : ℝ) ≤ t := h₁
  have hvt' : (v : ℝ) ≤ t' := h₂
  have ht0 : (t : ℝ) ≤ 0 := htI.2
  have ht0' : (t' : ℝ) ≤ 0 := htI'.2
  refine key _ _ _ _ _ _ ((h.limitRow Y hent i).shiftMetric_apply v) (Subtype.ext ?_)
    (Subtype.ext ?_)
  · change conjugateKernelMeasure (h.limitRow Y hent i).shiftMetric
        (h.limitRow Y hent i).shiftKernel t a.val v =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel ((z i).time + 1 / 2 + t)
        a.val ((z i).time + 1 / 2 + v)
    refine (LimitRow.shift_conjugateKernelMeasure_gen (h.limitRow Y hent i) _ _ _).trans ?_
    exact h.poleSource_conjugateKernelMeasure_eq_rb i hσ (by linarith) (by linarith) _
  · change conjugateKernelMeasure (h.limitRow Y hent i).shiftMetric
        (h.limitRow Y hent i).shiftKernel t' a'.val v =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel ((z i).time + 1 / 2 + t')
        a'.val ((z i).time + 1 / 2 + v)
    refine (LimitRow.shift_conjugateKernelMeasure_gen (h.limitRow Y hent i) _ _ _).trans ?_
    exact h.poleSource_conjugateKernelMeasure_eq_rb i hσ (by linarith) (by linarith) _

end CentredPastRows

/-! ## The assembly -/

/-- **`CentredLimitSplitReachBoundStatement` over the transfer child (a) and the proved (b).**
See the module docstring. -/
theorem centredLimitSplitReachBound_of_transfer
    (htr : CentredLimitRowKernelTransferStatement.{u} E) :
    CentredLimitSplitReachBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ hconv x r hr
  generalize c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) = c at hconv
  have hct := centredLimitPointsConverge_time_eq_rb hconv
  have hxt := centredLimitPointsConverge_time_eq_rb hr
  obtain ⟨tc, pc⟩ := c
  obtain ⟨tx, px⟩ := x
  obtain rfl : tc = tx := Subtype.ext (hct.trans hxt.symm)
  have hev := htr hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ (-1 / 2) (-1)
    (fun n => p (φ (κ n))) r ⟨tc, pc⟩ ⟨tc, px⟩ hconv hr (edist pc px)
    (fun τ h₁ _ => R.flow.wassersteinOnePrimal_kernel_le_edist τ tc h₁.le pc px)
    (by norm_num) 1 one_pos
  obtain ⟨ps, hps, -⟩ := hconv
  obtain ⟨rs, hrs, -⟩ := hr
  have hd : edist pc px ≠ ⊤ := edist_ne_top _ _
  set Λ : ℝ≥0 := ⟨(edist pc px).toReal + 2, by positivity⟩ with hΛ
  have hΛr : (Λ : ℝ) = (edist pc px).toReal + 2 := rfl
  have hδφ : Tendsto (fun n => δ (φ (κ n))) atTop (𝓝 0) :=
    h.tendsto.comp (hlim.1.comp hκ).tendsto_atTop
  have hκ4 := four_le_pstarLinKappa (Module.finrank ℝ E)
  have hc : 0 < 1 / (2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2) + 2)) := by
    have : 0 ≤ pstarLinKappa (Module.finrank ℝ E) * (1 + (Λ : ℝ)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    exact div_pos one_pos (by linarith)
  refine ⟨pstarHalfConstant (Module.finrank ℝ E) A * (1 + Λ), ?_⟩
  filter_upwards [hev, (tendsto_order.1 hδφ).2 _ hc] with n hn hdn a
  have hinv := (inv_lt_inv₀ hc (h.pos (φ (κ n)))).2 hdn
  rw [one_div, inv_inv] at hinv
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hks := h.kernelStart (φ (κ n))
  have htm := h.time (φ (κ n))
  have hig := h.inv_ge (φ (κ n))
  have hss : splittingStart (z (φ (κ n))).time (δ (φ (κ n))) 1 =
      (z (φ (κ n))).time - (δ (φ (κ n)))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hbase : (X (φ (κ n))).kernelStart ≤ (z (φ (κ n))).time - ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [e2]; linarith
  have hxb : (z (φ (κ n))).time ≤ (X (φ (κ n))).time := by linarith
  have hy : (z (φ (κ n))).time - ((1 / 2 : ℝ≥0) : ℝ) ≤ (z (φ (κ n))).time := by
    rw [e2]; linarith
  -- the slab time `-1`
  have hvS : (h.limitRow Y hent (φ (κ n))).shiftStart ≤ -1 := by
    rw [h.limitRow_shiftStart_eq]; linarith
  let v : (h.limitRow Y hent (φ (κ n))).slabPair.times :=
    ⟨-1, show (-1 : ℝ) ∈ Icc (h.limitRow Y hent (φ (κ n))).shiftStart 0 from ⟨hvS, by norm_num⟩⟩
  have hv₁ : v ≤ (ps n).time := by
    change (-1 : ℝ) ≤ ((ps n).time : ℝ)
    rw [(hps n).1]; norm_num
  have hv₂ : v ≤ (rs n).time := by
    change (-1 : ℝ) ≤ ((rs n).time : ℝ)
    rw [(hrs n).1]; norm_num
  have hW := hn (ps n) (rs n) (hps n).1 (hps n).2 (hrs n).1 (hrs n).2 v hv₁ hv₂ rfl
  have hpt : (z (φ (κ n))).time = (z (φ (κ n))).time + 1 / 2 + ((ps n).time : ℝ) := by
    rw [(hps n).1]; ring
  have hrt : (z (φ (κ n))).time = (z (φ (κ n))).time + 1 / 2 + ((rs n).time : ℝ) := by
    rw [(hrs n).1]; ring
  have hsv : (z (φ (κ n))).time - ((1 / 2 : ℝ≥0) : ℝ) =
      (z (φ (κ n))).time + 1 / 2 + (v : ℝ) := by
    rw [e2]; change _ = _ + (-1 : ℝ); ring
  rw [h.slab_wasserstein_eq_rb Y hent (φ (κ n)) v (ps n).time (rs n).time hv₁ hv₂ (ps n).point
    (rs n).point (hps n).2 (hrs n).2 hsv hpt hrt hbase hy hxb hy hxb] at hW
  have hmem : (r n, (z (φ (κ n))).time) ∈ kernelParabolicNeighborhood (X (φ (κ n))).isKernel
      (p (φ (κ n)), (z (φ (κ n))).time) Λ (1 / 2) (1 / 2) := by
    refine ⟨hbase, hxb, hy, hxb, le_add_of_nonneg_right (NNReal.coe_nonneg _), ?_⟩
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hd, ENNReal.one_ne_top⟩) hW
    rw [ENNReal.toReal_add hd ENNReal.one_ne_top, ENNReal.toReal_one] at hle
    rw [hΛr]
    exact lt_of_le_of_lt hle (by linarith)
  exact (X (φ (κ n))).abs_centredCoord_le_pstarHalf (h.pos _) (h.le _) hinv.le (h.regular _)
    (h.kernelStart _) (h.time _) (h.smooth _) (h.heat _) (h.entropy _) (h.split _) a hmem

end RicciFlow.Bamler.Structure
