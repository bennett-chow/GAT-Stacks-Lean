/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLinesChildrenPrime
import RicciFlow.Bamler.Structure.CentredBaseRowTransportChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof
import RicciFlow.Bamler.Structure.CentredBaseEntropyProof
import RicciFlow.Bamler.Structure.FLimitBaseChange
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrTransferTools
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow

/-! # Children of (a′) `CentredPastBaseChangeTransportStatement'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7123–7131 (`SYNChangeBaseConv`);
Bamler II, arXiv:2008.09298v2, Theorem 6.40 (`Thm_change_basepoints`), Definitions 5.1, 6.10,
9.11 and Lemma 3.4.

`centredPastBaseChangeTransport'_of_children` proves the frozen (a′)
(`CentredPastTiedLinesChildrenPrime.lean`) over seven children. The base limit is built from the
forward limit `(φ, R, C)`:

* **The base pair** `R' = BasePast.pair R x∞ hR`: the flow `R` shifted by `-t(x∞)` and restricted
  to `(-∞, 0]` (`BasePast.flow`), with the support pair of the conjugate heat kernel of the
  shifted `x∞` (`ofConjugateHeatFlowSupport`). Its times are `(-∞, 0]`, its compactness bounds
  and its singleton top slice are proved here (`ConjugateSupportPair.lean:409, :434`).
* **The slice isometries** `ι = BasePast.sliceIso`: the time relabelling, the unit rescaling and
  the support re-wrap (full support before the top, `MetricFlowPair.sliceSupport_eq_univ`).
* **The base correspondence** `C'`: `C` along `σ ∘ κ`, truncated to the open pasts of the poles
  (`fLimitChangeBasepoint`), shifted by `1/2`, transported along the row and limit isometries,
  and extended to the ambient `(-∞, 0]`.

The children, each a true statement of at most 400 lines:

1. `ShiftTransportTopStatement` (generic): shift and transport of an `𝔽`-convergence on compacts
   whose shifted limit domain misses its top time (top-time absorption).
2. `CentredBaseRowValIsoStatement` (rows): the base slab pair is almost always isometric to the
   re-pointed forward slab pair shifted by `1/2`, by maps that keep the underlying points.
3. `BasePastFutureContinuousStatement` (generic): future continuity of the base pair.
4. `BasePastRegularIffStatement` (generic): `ι` preserves regular parts.
5. `BasePastRepointedIsoStatement` (generic): the base pair is almost always isometric to the
   re-pointed limit `R_{< t(x∞)}` shifted, by the inverse of `ι`.
6. `ShiftTransportPointStatement` (generic): point convergence passes through the truncation, the
   shift, the transport and the ambient extension.
7. `ExtendAmbientReindexPointStatement` (generic): ambient extension commutes with reindexing
   for point convergence.

The subconvergence of the poles (`limitRowRegularScaleSubconverge'` with
`CentredPastRows.limitRow_centre_floor`), the change of basepoint (BP, `fLimitChangeBasepoint`)
and the base entropy (`centredBaseEntropy`) are proved inputs. No `hCharts`, Prop 17.3, Cor 17.2
frontier, `Unif`, `hOther`, Nash transfer, `prop161_frontier`, `NoncollapsedRFLimit*` statement,
Box210 or fixed-time nullity, `hBoot`, radius floor, window curvature bound, `Enlarged*`,
curvature decay, `Thm1550Compactness`, `TimeInvariant`, `Product` or compatible uniqueness of
`𝔽`-limits enters any child or the closer.

## Toy check (by hand)

Flat `ℝ⁴` rows (static large tori). `R` is the static flat flow with Gaussian measures, `x∞` is
the origin at time `-1/2`; the base pair is the same flow with the Gaussian of `(0, 0)`, and
`ι` is the identity of `ℝ⁴`. Every child holds and none is vacuous: (1), (6), (7) with constant
static pairs and the identity isometries; (2), (5) with the identity maps; (3) static flows are
future continuous; (4) every point is regular on both sides.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The base pair and the slice isometries -/

namespace BasePast

theorem time_nonpos
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    (x.time : ℝ) ≤ 0 :=
  hR.subset x.time.2

/-- The closed past `(-∞, 0]` lies in the times of `R` shifted by `-t(x)`. -/
theorem iic_subset
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    Iic (0 : ℝ) ⊆ parabolicTimes R.times 1 (-(x.time : ℝ)) := by
  intro s hs
  change (s - -(x.time : ℝ)) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ R.times
  refine hR.symm.subset (mem_Iic.mpr ?_)
  rw [NNReal.coe_one, one_pow, div_one]
  linarith [mem_Iic.mp hs, time_nonpos R x hR]

/-- **The shifted flow**: `R` shifted by `-t(x)` (so that `x` sits at time `0`), restricted to
`(-∞, 0]`. -/
def flow
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    MetricFlow.{u} (Iic (0 : ℝ)) :=
  (R.flow.parabolicRescale 1 (-(x.time : ℝ))).restrict (iic_subset R x hR)

theorem preTime_zero
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    parabolicPreTime (⟨0, iic_subset R x hR isGreatest_Iic.1⟩ :
      parabolicTimes R.times 1 (-(x.time : ℝ))) = x.time :=
  Subtype.ext (by simp)

/-- The point `x`, at time `0` of the shifted flow. -/
def pole
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    (flow R x hR).Slice ⟨0, isGreatest_Iic.1⟩ :=
  R.flow.parabolicRescaleEquiv 1 (-(x.time : ℝ)) _
    (R.flow.sliceCongr (preTime_zero R x hR).symm x.point)

/-- The conjugate heat kernel of the shifted `x`. -/
def kernel
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    (flow R x hR).ConjugateHeatFlow :=
  (flow R x hR).conjugateHeatKernelOfGreatest isGreatest_Iic (pole R x hR)

/-- **The base pair** `R'`: the support pair of the conjugate heat kernel of the shifted `x`. -/
@[reducible] def pair
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  MetricFlowPair.ofConjugateHeatFlowSupport (kernel R x hR)

theorem pair_times
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    (pair R x hR).times = Iic 0 :=
  rfl

/-- Before the top, the kernel of the shifted `x` has full support (`Prop_supp_XX` for `R`). -/
theorem kernel_support_eq_univ
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    (t : Iic (0 : ℝ)) (ht : (t : ℝ) < 0) :
    ((kernel R x hR).probability t : Measure ((flow R x hR).Slice t)).support = univ := by
  apply eq_univ_of_forall
  intro y
  have hlt : t < (⟨0, isGreatest_Iic.1⟩ : Iic (0 : ℝ)) := ht
  have hlt' : parabolicPreTime (⟨t, iic_subset R x hR t.2⟩ :
        parabolicTimes R.times 1 (-(x.time : ℝ))) <
      parabolicPreTime (⟨0, iic_subset R x hR isGreatest_Iic.1⟩ :
        parabolicTimes R.times 1 (-(x.time : ℝ))) :=
    parabolicPreTime_lt_iff.mpr hlt
  obtain ⟨z, rfl⟩ := (R.flow.parabolicRescaleEquiv 1 (-(x.time : ℝ))
    ⟨t, iic_subset R x hR t.2⟩).surjective y
  rw [kernel, conjugateHeatKernelOfGreatest_probability]
  change _ ∈ ((R.flow.parabolicRescale 1 (-(x.time : ℝ))).kernel ⟨t, iic_subset R x hR t.2⟩
    ⟨0, iic_subset R x hR isGreatest_Iic.1⟩ hlt.le (R.flow.parabolicRescaleEquiv 1 _ _
      (R.flow.sliceCongr (preTime_zero R x hR).symm x.point))).support
  rw [parabolicRescale_kernel_apply]
  have hcont : Continuous (R.flow.parabolicRescaleEquiv 1 (-(x.time : ℝ))
      ⟨t, iic_subset R x hR t.2⟩) := ScaledMetric.continuous_mk
  refine Measure.mem_support_map_of_continuous _ hcont ?_
  rw [← MetricFlow.sliceSupport_eq_kernel_support R.flow _ _ hlt', R.sliceSupport_eq_univ]
  exact mem_univ z

/-- **The slice isometries** `ι_t : R_t ≃ᵢ R'_{t'}`, `t' = t - t(x) < 0`: time relabelling, unit
rescaling and the support re-wrap. -/
def sliceIso
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    (t : R.times) (t' : (pair R x hR).times) (ht : (t' : ℝ) = t - x.time)
    (hlt : (t : ℝ) < x.time) : R.flow.Slice t ≃ᵢ (pair R x hR).flow.Slice t' :=
  ((R.flow.sliceCongr (Subtype.ext (by simp [ht]) : t = parabolicPreTime
      (⟨t', iic_subset R x hR t'.2⟩ : parabolicTimes R.times 1 (-(x.time : ℝ))))).trans
    (ScaledMetric.isometryEquivOne _)).trans
    (MetricFlowPair.ofConjugateHeatFlowSupportSliceIsometry (kernel R x hR) t'
      (kernel_support_eq_univ R x hR t' (by rw [ht]; linarith))).symm

/-- `H`-concentration passes to the shifted flow. -/
theorem flow_isHConcentrated
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) :
    (flow R x hR).IsHConcentrated H :=
  IsHConcentrated.restrict _
    ((isHConcentrated_parabolicRescale_iff R.flow 1 (-(x.time : ℝ)) H).mpr hH) _

/-- The compactness bounds of the base pair (journal Definition 7.1 with `V = 0`). -/
theorem pair_compactnessBounds
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) {J : Set ℝ}
    (hJ : J ⊆ Iic 0) : (pair R x hR).CompactnessBounds J H 0 (fun _ => 1) 1 :=
  compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest isGreatest_Iic
    (pole R x hR) hJ (flow_isHConcentrated R x hR hH) zero_le_one (fun _ _ => le_rfl)

/-- The top slice of the base pair is the single point `x`. -/
theorem pair_hasSingletonSlice
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0) :
    (pair R x hR).HasSingletonSlice 0 :=
  hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest isGreatest_Iic
    (pole R x hR)

end BasePast

/-! ## The children -/

/-- **Child 1: shift and transport of an `𝔽`-convergence on compacts, with top-time absorption**
(Bamler II Definitions 5.4, 5.5 and 6.1, compact-interval form; Section 6.8 at scale `1`).
Let pairs `P o` converge on compacts within `C` with `J = ∅`. Let `G o` be pairs over `K o`
with almost-always isometries `e o : G o ≅ (P o)^{1, t₀}`. Suppose `K none ≤ τ`, every time of
`K none` below `τ` unshifts into `I none`, a time of `K none` unshifting into `I (some n)` lies in
`K (some n)`, and every `K (some n)` is order connected and contains `τ`. Then the `G o`
converge on compacts, with `J = ∅`, within `C^{1, t₀}` transported along the `e o` and extended
to any measurable ambient `B` containing the shifted ambient.

*Why true (route).* For windows `[a, b]` with `b < τ` this is
`convergesWithinOnCompacts_shift_transport`, with the null set `B \ A^{1, t₀}` in the window put
in the exceptional set. A window `[a, τ]` is absorbed: a comparison on `[a, τ - η]` of radius `r`
becomes one on `[a, τ]` with the extra exceptional set `(τ - η, τ]` and radius
`(r² + η)^{1/2}`; eventual inclusion of `[a, τ]` in `K (some n)` follows from that of
`[a, τ - η]` and `τ ∈ K (some n)` by order connectedness. Size: 150–250.

*Refute verdict.* Not vacuous: constant static pairs over `(-∞, 0]` with identity isometries,
`t₀ = 0`, `τ = 0`. The hypothesis `τ ∈ K (some n)` is needed (otherwise `[a, τ]` never lies in
`K (some n)`). Junk: the extended ambient has empty fibres off `A^{1, t₀}`, a null set in every
window, which the exceptional sets absorb. -/
def ShiftTransportTopStatement : Prop :=
  ∀ {I K : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A},
    ConvergesWithinOnCompacts P C ∅ →
    ∀ (t₀ τ : ℝ) (G : ∀ o, MetricFlowPair.{u} (K o))
      (e : ∀ o, AEIsometry (G o) ((P o).parabolicRescale 1 t₀)) {B : Set ℝ}
      (hAB : parabolicTimes A 1 t₀ ⊆ B), MeasurableSet B →
    (∀ t ∈ K none, t ≤ τ) → (∀ t ∈ K none, t < τ → t - t₀ ∈ I none) →
    (∀ n, ∀ t ∈ K none, t - t₀ ∈ I (some n) → t ∈ K (some n)) →
    (∀ n, τ ∈ K (some n)) → (∀ n, (K (some n)).OrdConnected) →
    ConvergesWithinOnCompacts G (((C.parabolicRescale 1 t₀).transportAEFlowIsometry
      fun o => (e o).toAEFlowIsometry).extendAmbient hAB) ∅

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

variable (E) in
/-- **Child 2: the base slab pair is the re-pointed forward slab pair, shifted, point by point**
(Bamler III line 7123; the base rows are the forward rows pointed at `(pᵢ, zᵢ)`). For the forward
slab point `xp` at shifted time `-1/2` with value `pᵢ`, the base slab pair is almost always
isometric to the forward slab pair re-pointed at `xp` and shifted by `+1/2`, the isometry is
defined at every base time `s < 0`, and it keeps the underlying point of `M`.

*Why true (route).* Both are support pairs of regular-slab kernels of the same solution, which
agree on the common slab (`atRegularPole_conjugateKernelMeasure_eq`) and have full support before
their poles. The slice maps are the explicit re-wraps `sliceIso` / `qVal_sliceIso`
(`CentredBaseRowSlabIdentificationProof.lean:279–322`) composed with the shift by `+1/2`, which
keep `Subtype.val`; kernels and probabilities match as in
`isAEIsometricOn_repointed_shift`. The base top time `0` (forward `-1/2`) is the only missing
time. Size: 200–300.

*Refute verdict.* Not vacuous (static flat rows; the identity of `M`). Without the value
hypothesis on `xp` the statement is false (another basepoint has another conjugate flow). -/
def CentredBaseRowValIsoStatement : Prop :=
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
    (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ)
    (xp : (h.limitRow Y hent i).slabPair.flow.SpaceTime),
    (xp.time : ℝ) = -1 / 2 → Subtype.val xp.point = p i →
    ∃ ε : AEIsometry (h.baseRow Y' hent' i).slabPair
        (((h.limitRow Y hent i).slabPair.repointed xp.time xp.point).parabolicRescale 1 (1 / 2)),
      (∀ s ∈ Icc (h.baseRow Y' hent' i).shiftStart 0, s < 0 → s ∈ ε.times) ∧
      ∀ (s : ℝ) (hs : s ∈ ε.times)
        (v : (h.baseRow Y' hent' i).slabPair.flow.Slice ⟨s, ε.subset_left hs⟩),
        (Subtype.val (ScaledMetric.val (ε.iso.slice ⟨s, hs⟩ v)) : (X i).data.M) =
          (Subtype.val v : (X i).data.M)

/-- **Child 3: future continuity of the base pair** (Bamler II Definition 4.7). If `R` is future
continuous, so is `BasePast.pair R x hR`.

*Why true (route).* The shifted restriction of `R` is future continuous
(`IsFutureContinuous.parabolicRescale`, `IsFutureContinuousAt.restrict`). At a time `t' < 0`
future continuity is local in time: on `[t', t' + ε)` with `t' + ε < 0` the support slices are
whole slices (`BasePast.kernel_support_eq_univ`), so the restricted flow agrees with the shifted
flow there. At `t' = 0` the future of the top time is the single time `0`. Size: 150–250.

*Refute verdict.* Not vacuous (static flows). The top slice is a point, but future continuity at
earlier times never reaches it before a positive time gap, so it is harmless. -/
def BasePastFutureContinuousStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0),
    R.flow.IsFutureContinuous → (BasePast.pair R x hR).flow.IsFutureContinuous

/-- **Child 4: the slice isometries preserve regular parts** (Bamler II Definition 9.11,
Theorem 9.12: the regular part is intrinsic). For `t < t(x)` and `t' = t - t(x)`,
`(y, t) ∈ ℛ(R)` iff `(ι y, t') ∈ ℛ(R')`.

*Why true (route).* Both points are interior to open windows: `R` restricted to `(-∞, t(x))`
and `R'` restricted to `(-∞, 0)` (`isRegularPoint_restrict_iff`). On these windows the support
restriction is a flow isometry (full support) and the shift is undone by `unshiftChart`
(`CentredRegularRicciTransportProof.lean:242`) one way and by the converse chart shift the other
way; flow isometries preserve regular points (`FlowIsometry.isRegularPoint_iff`). Size: 250–350.

*Refute verdict.* Not vacuous (static flat flows: every point regular on both sides). The top
slice of `R'` is excluded (`t' < 0`). -/
def BasePastRegularIffStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    (t : R.times) (t' : (BasePast.pair R x hR).times) (ht : (t' : ℝ) = t - x.time)
    (hlt : (t : ℝ) < x.time) (v : R.flow.Slice t),
    (⟨t, v⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
      (⟨t', BasePast.sliceIso R x hR t t' ht hlt v⟩ : (BasePast.pair R x hR).flow.SpaceTime) ∈
        (BasePast.pair R x hR).flow.regularPart

/-- **Child 5: the base pair is the re-pointed limit, shifted** (Bamler II Theorem 6.40 limit
side, Lemma 3.4). For `t₀ = -t(x)` the base pair is almost always isometric to
`(R_{< t(x)}, ν_x)` shifted by `t₀`, defined at every time `s < 0`, and the isometry inverts `ι`.

*Why true (route).* At `s < 0` the slice of the base pair is the whole shifted slice of `R`
(full support), so the slice maps are the support inclusions; kernels match by
`ofConjugateHeatFlowSupport_map_kernel`, and the probabilities are both the shifted kernel of
`x` (`conjugateHeatKernelOfGreatest_probability`, `map_sliceCongr_kernel`). Size: 100–150.

*Refute verdict.* Not vacuous (static flows, identity maps). The top time `0` is the only
missing time; it is null. -/
def BasePastRepointedIsoStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x : R.flow.SpaceTime) (hR : R.times = Iic 0)
    (t₀ : ℝ), (x.time : ℝ) = -t₀ →
    ∃ ε : AEIsometry (BasePast.pair R x hR)
        ((R.repointed x.time x.point).parabolicRescale 1 t₀),
      (∀ s : ℝ, s < 0 → s ∈ ε.times) ∧
      ∀ (t : R.times) (t' : (BasePast.pair R x hR).times) (ht : (t' : ℝ) = t - x.time)
        (hlt : (t : ℝ) < x.time) (hε : (t' : ℝ) ∈ ε.times) (v : R.flow.Slice t),
        (⟨parabolicPreTime ⟨t', ε.subset_right hε⟩,
          ScaledMetric.val (ε.iso.slice ⟨t', hε⟩ (BasePast.sliceIso R x hR t t' ht hlt v))⟩ :
            (R.repointed x.time x.point).flow.SpaceTime) = ⟨⟨t, t.2, hlt⟩, v⟩

/-- **Child 6: point convergence through truncation, shift, transport and ambient extension**
(Bamler II Definition 6.10 with Lemma 3.4 and Definition 3.7). Let points `Zc o` converge within
`C`, before the re-pointing times `Tp o`. Let `e o : G o ≅ ((P o)_{< Tp o}, ν_{xp o})^{1, t₀}` be
defined at every time of `G o` up to `Z' o`, carrying `Z' o` to the shifted `Zc o`. Then the
`Z' o` converge within the truncated (as in `fLimitChangeBasepoint`), shifted, transported and
extended correspondence, if the truncation keeps the pasts (`hdown`), its ambient is measurable,
and the extended ambient agrees with the shifted ambient before `Z' none`.

*Why true (route).* `ShiftCorr.pointConvergesWithin_truncate`, then
`ShiftCorr.pointConvergesWithin_parabolicRescale`; the transport along `e o` keeps the kernels
of the points at every time up to `Z' o` (`FlowIsometryOver.map_kernel`), and the null sets
`(P o)^{1, t₀} \ (e o).times` go into the exceptional sets; the ambient extension adds no time
before `Z' none`. Size: 250–400.

*Refute verdict.* Not vacuous (constant static families, identity maps). Without the definition
hypothesis on `e o` the kernels of `Z' o` could not be compared at all past times. -/
def ShiftTransportPointStatement : Prop :=
  ∀ {I K : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    (Tp : ∀ o, (P o).times) (xp : ∀ o, (P o).flow.Slice (Tp o)) (t₀ : ℝ)
    (G : ∀ o, MetricFlowPair.{u} (K o))
    (ε : ∀ o, AEIsometry (G o) (((P o).repointed (Tp o) (xp o)).parabolicRescale 1 t₀))
    {B : Set ℝ} (hAB : parabolicTimes (A ∩ ((P none).times ∩ Iio (Tp none : ℝ))) 1 t₀ ⊆ B)
    (Zc : ∀ o, (P o).flow.SpaceTime) (hZlt : ∀ o, ((Zc o).time : ℝ) < Tp o)
    (Z' : ∀ o, (G o).flow.SpaceTime),
    C.PointConvergesWithin (fun o => (Zc o).time) (fun o => (Zc o).point) ∅ →
    (∀ o, ((Z' o).time : ℝ) = (Zc o).time + t₀) →
    (∀ o, ∀ s ∈ (G o).times, s ≤ (Z' o).time → s ∈ (ε o).times) →
    (∀ o (hε : ((Z' o).time : ℝ) ∈ (ε o).times),
      (⟨parabolicPreTime ⟨_, (ε o).subset_right hε⟩,
        ScaledMetric.val ((ε o).iso.slice ⟨_, hε⟩ (Z' o).point)⟩ :
          ((P o).repointed (Tp o) (xp o)).flow.SpaceTime) =
        ⟨⟨(Zc o).time, (Zc o).time.2, hZlt o⟩, (Zc o).point⟩) →
    (∀ o, ∀ s : ℝ, s < (Tp none : ℝ) → s ∈ (P o).times → s < (Tp o : ℝ)) →
    MeasurableSet (A ∩ ((P none).times ∩ Iio (Tp none : ℝ))) →
    (∀ s : ℝ, s < (Z' none).time → s ∈ B →
      s ∈ parabolicTimes (A ∩ ((P none).times ∩ Iio (Tp none : ℝ))) 1 t₀) →
    ((((C.truncate (fun o => (P o).times ∩ Iio (Tp o : ℝ)) (fun _ => inter_subset_left)
      (inter_subset_left : A ∩ ((P none).times ∩ Iio (Tp none : ℝ)) ⊆ A)).parabolicRescale 1
        t₀).transportAEFlowIsometry fun o => (ε o).toAEFlowIsometry).extendAmbient
          hAB).PointConvergesWithin (fun o => (Z' o).time) (fun o => (Z' o).point) ∅

/-- **Child 7** (generic). Point convergence within the ambient extension of a reindexed
correspondence gives it within the reindexing of the ambient extension: the fibres of both are
the original fibres at the original ambient times and empty elsewhere. -/
def ExtendAmbientReindexPointStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A B : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} F A) (hAB : A ⊆ B) (ρ : ℕ → ℕ)
    (T : ∀ o, I (Option.map ρ o)) (x : ∀ o, (F (Option.map ρ o)).Slice (T o)) (J : Set ℝ),
    ((C.reindex (Option.map ρ)).extendAmbient hAB).PointConvergesWithin T x J →
      ((C.extendAmbient hAB).reindex (Option.map ρ)).PointConvergesWithin T x J

/-! ## The closer -/

/-- **(a′) over its seven children** (Bamler III lines 7123–7131). Along `σ` the poles subconverge
within `C` to `x∞` at time `-1/2` (`limitRowRegularScaleSubconverge'`). The change of basepoint
(BP) gives the convergence of the re-pointed forward rows within `C` truncated; child 2 and
child 5 give the isometries of the base slab pairs and of `R' = BasePast.pair R x∞` with the
shifted re-pointed pairs; child 1 transports the convergence to `(φ ∘ σ ∘ κ, R', C')`. Child 3
gives future continuity, child 4 the regular parts, and child 6 the compatibility: row points
converging within `C` to `x` along `σ ∘ κ ∘ ρ` give base points (the same points of `M`, by the
row isometries) converging within `C'` to `ι x` along `ρ`. -/
theorem centredPastBaseChangeTransport'_of_children
    (h1 : ShiftTransportTopStatement.{u}) (h2 : CentredBaseRowValIsoStatement.{u} E)
    (h3 : BasePastFutureContinuousStatement.{u}) (h4 : BasePastRegularIffStatement.{u})
    (h5 : BasePastRepointedIsoStatement.{u}) (h6 : ShiftTransportPointStatement.{u})
    (h7 : ExtendAmbientReindexPointStatement.{u}) :
    CentredPastBaseChangeTransportStatement'.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ
  have hR : R.times = Iic 0 := hlim.2.1
  have hH := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  -- (a′1) the poles subconverge along `σ`
  obtain ⟨ρ₀, hρ₀, hfl⟩ := h.limitRow_centre_floor Y hent
  obtain ⟨κ, hκ, xinf, xs, hxs, hpt⟩ := limitRowRegularScaleSubconverge' (E := E) Y
    (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim (1 / 2)
    (by norm_num) ρ₀ hρ₀ σ hσ (fun _ => 1 / 2) tendsto_const_nhds
    (fun k => p (φ (σ k))) (fun k => hfl (φ (σ k)))
  have hxs1 : ∀ n, ((xs n).time : ℝ) = -1 / 2 := fun n => by
    have h1 : ((xs n).time : ℝ) = -(1 / 2) := (hxs n).1
    linarith
  have hxt : (xinf.time : ℝ) = -1 / 2 := by
    have hT : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xinf.time : ℝ)) :=
      ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpt).1
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr fun n => (hxs1 n).symm)
  have hθ : StrictMono (σ ∘ κ) := hσ.comp hκ
  have hleft : ∃ s : ℝ, s < (xinf.time : ℝ) ∧ Ioo s (xinf.time : ℝ) ⊆ R.times :=
    ⟨-1, by rw [hxt]; norm_num, fun t ht => by
      rw [hR]
      exact mem_Iic.mpr (by linarith [ht.2])⟩
  -- (BP) the re-pointed forward rows converge within `C` truncated
  have hBP := ((hlim.2.2.2.2.2.2.2).comp_strictMono hθ).repointed ordConnected_Iic hH _ _ hpt
    hleft
  have hent' : h.BaseEntropy A := centredBaseEntropy hdim A X e y w T₀ L z p B δ D h
  -- the isometries of the limit and of the rows
  obtain ⟨einf, heinf_times, heinf_map⟩ := h5 R xinf hR (1 / 2) (by rw [hxt]; norm_num)
  have hrow := fun n => h2 hdim A X e y w T₀ L z p B δ D h Y hent A hent' (φ ((σ ∘ κ) n))
    (xs n) (hxs1 n) (hxs n).2
  choose er her_times her_val using hrow
  let eF : ∀ o, AEIsometry
      (limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR) o)
      (((limitRowFamily (h.limitRow Y hent) φ R (o.map (σ ∘ κ))).repointed
        (SmoothConvergence.extend
          (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs o).time
        (SmoothConvergence.extend
          (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
            o).point).parabolicRescale 1 (1 / 2)) :=
    fun o => match o with
    | none => einf
    | some n => er n
  have hfwd : ∀ k, (h.limitRow Y hent k).shiftStart = (h.baseRow A hent' k).shiftStart - 1 / 2 :=
    fun k => by
      simp only [LimitRow.shiftStart, splittingStart, inv_inv, one_pow, mul_one]
      ring
  have hAB : parabolicTimes (Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ))) 1 (1 / 2) ⊆
      Iic 0 := by
    intro s hs
    have h2 : (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 < (xinf.time : ℝ) :=
      (show (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈
        Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ)) from hs).2.2
    rw [hxt, NNReal.coe_one, one_pow, div_one] at h2
    exact mem_Iic.mpr (by linarith)
  -- (a′3) shift and transport: the base rows converge within `C'`
  have hconv := h1 hBP (1 / 2) 0
    (limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)) eF hAB
    measurableSet_Iic (fun t ht => ht)
    (fun t ht hlt => ⟨mem_Iic.mpr (by linarith),
      show t - 1 / 2 < (xinf.time : ℝ) by rw [hxt]; linarith⟩)
    (fun n t ht hn => by
      have h3 := (show t - 1 / 2 ∈ Icc (h.limitRow Y hent (φ ((σ ∘ κ) n))).shiftStart 0
        from hn.1).1
      rw [hfwd] at h3
      exact (⟨by linarith, ht⟩ : t ∈ Icc (h.baseRow A hent' (φ ((σ ∘ κ) n))).shiftStart 0))
    (fun n => (LimitRow.isGreatest_slab (h.baseRow A hent' (φ ((σ ∘ κ) n)))).1)
    (fun _ => ordConnected_Icc)
  have : ∀ t, CompleteSpace (C.Space t) := hlim.2.2.2.2.2.1
  have : ∀ t, SeparableSpace (C.Space t) := hlim.2.2.2.2.2.2.1
  refine ⟨κ, hκ, A, hent', BasePast.pair R xinf hR, _, ⟨hlim.1.comp hθ, rfl,
    h3 R xinf hR hlim.2.2.1, fun J hJ => BasePast.pair_compactnessBounds R xinf hR hH hJ,
    BasePast.pair_hasSingletonSlice R xinf hR, ?_, ?_, hconv⟩,
    fun t t' ht hlt => BasePast.sliceIso R xinf hR t t' (by rw [ht, hxt]; ring)
      (by rw [hxt]; exact hlt), fun t t' ht hlt v => h4 R xinf hR t t' _ _ v, ?_⟩
  · exact fun t => @Correspondence.extendAmbient_completeSpace _ _ _ _ _ _ _
      (fun _ => by change CompleteSpace (ScaledMetric 1 (C.Space _)); infer_instance) t
  · exact fun t => @Correspondence.extendAmbient_separableSpace _ _ _ _ _ _ _
      (fun _ => by change SeparableSpace (ScaledMetric 1 (C.Space _)); infer_instance) t
  -- (a′4) compatibility
  intro t t' ht hlt v _ ρ _ xs' hcv
  obtain ⟨ys, hys, hpc⟩ := hcv
  have hpc' := (SmoothConvergence.pointConvergesWithin_reindex_map_map_iff (C := C)
    (σ := σ ∘ κ) (κ := ρ) (⟨t, v⟩ : R.flow.SpaceTime) ys).2 hpc
  have hyt : ∀ n, ((ys n).time : ℝ) = t := fun n => (hys n).1
  have hlt' : (t : ℝ) < xinf.time := by rw [hxt]; exact hlt
  have hltn : ∀ n, ((ys n).time : ℝ) < (xs (ρ n)).time := fun n => by
    rw [hyt, hxs1]
    exact hlt
  -- the base points: the same points of `M`, through the row isometries
  have hpts : ∀ n, ∃ q : (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).slabPair.flow.SpaceTime,
      (q.time : ℝ) = t' ∧ Subtype.val q.point = xs' n ∧
      ∀ hε : (q.time : ℝ) ∈ (er (ρ n)).times,
        (⟨parabolicPreTime ⟨_, (er (ρ n)).subset_right hε⟩,
          ScaledMetric.val ((er (ρ n)).iso.slice ⟨_, hε⟩ q.point)⟩ :
          ((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
            (xs (ρ n)).point).flow.SpaceTime) =
          ⟨⟨(ys n).time, (ys n).time.2, hltn n⟩, (ys n).point⟩ := by
    intro n
    have hmem : (t' : ℝ) ∈ Icc (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).shiftStart 0 := by
      have h3 := (show ((ys n).time : ℝ) ∈
        Icc (h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).shiftStart 0 from (ys n).time.2).1
      rw [hfwd, hyt] at h3
      exact ⟨by rw [ht]; linarith, by rw [ht]; linarith⟩
    have hdef : (t' : ℝ) ∈ (er (ρ n)).times :=
      her_times (ρ n) t' hmem (by rw [ht]; linarith)
    have hpre : (⟨(ys n).time, (ys n).time.2, hltn n⟩ :
        ((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
          (xs (ρ n)).point).times) = parabolicPreTime ⟨t', (er (ρ n)).subset_right hdef⟩ :=
      Subtype.ext (by simp [hyt, ht])
    let q : (h.baseRow A hent' (φ ((σ ∘ κ) (ρ n)))).slabPair.flow.SpaceTime :=
      ⟨⟨t', (er (ρ n)).subset_left hdef⟩, ((er (ρ n)).iso.slice ⟨t', hdef⟩).symm
        (ScaledMetric.mk ((((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hpre (ys n).point)))⟩
    have hq : ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point) =
        (((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hpre (ys n).point) := by
      exact congrArg ScaledMetric.val (IsometryEquiv.apply_symm_apply _ _)
    have hsc : ∀ (a b : ((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
        (xs (ρ n)).time (xs (ρ n)).point).times) (hab : a = b)
        (r : ((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.Slice a),
        (Subtype.val ((((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed
          (xs (ρ n)).time (xs (ρ n)).point).flow.sliceCongr hab r)) :
            (X (φ ((σ ∘ κ) (ρ n)))).data.M) = (Subtype.val r : (X (φ ((σ ∘ κ) (ρ n)))).data.M) := by
      intro a b hab r
      subst hab
      rfl
    refine ⟨q, rfl, ?_, fun _ => ?_⟩
    · have hv := her_val (ρ n) t' hdef q.point
      have hw : (Subtype.val (ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point)) :
          (X (φ ((σ ∘ κ) (ρ n)))).data.M) = Subtype.val (ys n).point := by
        rw [hq]
        exact hsc _ _ hpre _
      exact hv.symm.trans (hw.trans (hys n).2)
    · change (⟨parabolicPreTime ⟨t', (er (ρ n)).subset_right hdef⟩,
        ScaledMetric.val ((er (ρ n)).iso.slice ⟨t', hdef⟩ q.point)⟩ :
          ((h.limitRow Y hent (φ ((σ ∘ κ) (ρ n)))).slabPair.repointed (xs (ρ n)).time
            (xs (ρ n)).point).flow.SpaceTime) = _
      rw [hq]
      exact ShiftCorr.spaceTime_mk_sliceCongr _ hpre _
  choose ys' hys't hys'v hys'm using hpts
  have key := h6 (fun o => limitRowFamily (h.limitRow Y hent) φ R ((o.map ρ).map (σ ∘ κ)))
    ((C.reindex (Option.map (σ ∘ κ))).reindex (Option.map ρ))
    (fun o => (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
        (o.map ρ)).time)
    (fun o => (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (σ ∘ κ))) xinf xs
        (o.map ρ)).point) (1 / 2)
    (fun o => limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)
      (o.map ρ)) (fun o => eF (o.map ρ)) hAB
    (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.limitRow Y hent) φ R ((o.map ρ).map (σ ∘ κ)))
      (⟨t, v⟩ : R.flow.SpaceTime) ys)
    (fun o => match o with
      | none => hlt'
      | some n => hltn n)
    (SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.baseRow A hent') (φ ∘ σ ∘ κ) (BasePast.pair R xinf hR)
        (o.map ρ))
      (⟨t', BasePast.sliceIso R xinf hR t t' (by rw [ht, hxt]; ring) hlt' v⟩ :
        (BasePast.pair R xinf hR).flow.SpaceTime) ys') hpc'
    (fun o => match o with
      | none => ht
      | some n => by
          change ((ys' n).time : ℝ) = (ys n).time + 1 / 2
          rw [hys't n, hyt n]
          exact ht)
    (fun o => match o with
      | none => fun s _ hs => heinf_times s (by
          have hs' : s ≤ (t' : ℝ) := hs
          rw [ht] at hs'
          linarith)
      | some n => fun s hs hle => her_times (ρ n) s hs (by
          have hs' : s ≤ ((ys' n).time : ℝ) := hle
          rw [hys't n, ht] at hs'
          linarith))
    (fun o => match o with
      | none => fun hε => heinf_map t t' _ hlt' hε v
      | some n => fun hε => hys'm n hε)
    (fun o => match o with
      | none => fun _ hs _ => hs
      | some n => fun s hs _ => by
          have hs' : s < (xinf.time : ℝ) := hs
          change s < ((xs (ρ n)).time : ℝ)
          rw [hxs1]
          rw [hxt] at hs'
          exact hs')
    (by
      have hRm : MeasurableSet R.times := by rw [hR]; exact measurableSet_Iic
      exact measurableSet_Iic.inter (hRm.inter measurableSet_Iio))
    (fun s hs _ => by
      have hs' : s < (t' : ℝ) := hs
      change (s - 1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ Iic (0 : ℝ) ∩ (R.times ∩ Iio (xinf.time : ℝ))
      rw [NNReal.coe_one, one_pow, div_one, hxt]
      rw [ht] at hs'
      exact ⟨mem_Iic.mpr (by linarith), hR.symm.subset (mem_Iic.mpr (by linarith)),
        mem_Iio.mpr (by linarith)⟩)
  exact ⟨ys', fun n => ⟨hys't n, hys'v n⟩, h7 _ hAB ρ _ _ _ key⟩

end RicciFlow.Bamler.Structure
