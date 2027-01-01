/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitCoreChildren
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFlat

/-! # The past flat-limit core of `Lem_improve_rrm_10`, split at the `𝔽`-limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7148). Units as in `CentredPastFlatLimitCoreChildren.lean`: `r = 1` in the rows,
paper time `-1 + 2 (τ - zᵢ)`. The rows are pointed at `(pᵢ, zᵢ + 1/2)` (paper time `0`, as the
paper does on line 7107), so *shifted* time `σ = τ - zᵢ - 1/2` is paper time divided by two:
the centre `(pᵢ, zᵢ)` sits at `σ = -1/2`, the past ball at `σ = -5/8`, the enlarged past window
`[zᵢ - 3/16, zᵢ - 1/32]` is `σ ∈ [-11/16, -17/32]`, inside the paper's `(-3/2, -1)`, i.e.
`σ ∈ (-3/4, -1/2)`.

Two frozen targets of `CentredPastFlatLimitCoreChildren.lean` are closed here:

* `CentredPastEnlargedRadiusFloorStatement`, by `centredPastEnlargedRadiusFloor_of_children`;
* `CentredPastEnlargedFlatUnderFloorStatement`, by `centredPastEnlargedFlatUnderFloor_of_children`.

## The adapter (proved structure, one analytic child)

`CentredPastRows` bundles the row hypotheses of both targets. `CentredPastRows.limitRow` turns
the rows into a `LimitRow` family pointed at `(pᵢ, zᵢ + 1/2)` on `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`, with the
genuine regular-slab kernel (`ClosedUnitRicciSource.atRegularPole`) and tolerance
`(1/2 + δᵢ⁻¹)⁻¹ → 0`. The only non-structural field is the entropy bound at the new pole, which is
the adapter child `CentredPoleForwardEntropyStatement`.

## The children (all stated over one `𝔽`-limit `(φ, R, C)` of that family)

1. `CentredPoleForwardEntropyStatement` (adapter; entropy comparison, line 7102).
2. `LimitRowSubseqSlabLimitStatement` (compactness, lines 7101–7106).
3. `CentredLimitCentreClaimStatement` (the Claim, lines 7110–7121).
4. `CentredLimitPastSplittingStatement` (splitting maps converge, lines 7129–7131).
5. `CentredLimitPastRicciFlatStatement` (`Thm_limit_from_static`, line 7136).
6. `TwoSplitRicciFlatFlatnessStatement` (generic: `Ric = 0` and `n - 2` parallel coordinates
   give `Rm = 0`, line 7136).
7. `CentredLimitFlatComponentStatement` (complete flat component, lines 7138–7146).
8. `LimitRowWorldlineTransportStatement` (generic: convergence along a regular worldline).
9. `CentredLimitBallCaptureStatement` (capture of the past balls and transfer back).

Prop 16.1 (`EpsRegCodimTwoDomainStatement`) enters only child 7, as a named binder (line 7131
uses it for the global product `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ²`). No child takes
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlargedRadiusFloorStatement`, `CentredPastCurvatureDecayStatement` or any curvature
floor on past balls as a hypothesis: the only row curvature input is `r_Rm(pᵢ, zᵢ) ≥ 1` and the
fiber floor, as in the paper.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, all-`Δ`/all-`φ`, fixed-time nullity, `prop161_frontier` or
`cor162_canonical_frontier` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## The row hypotheses, bundled -/

/-- The row hypotheses of `CentredPastEnlargedRadiusFloorStatement`, verbatim. -/
structure CentredPastRows (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < δ i
  tendsto : Tendsto δ atTop (𝓝 0)
  le : ∀ i, δ i ≤ 1 / 100
  fiber_tendsto : Tendsto D atTop atTop
  det : ∀ i, (B i).det ≠ 0
  regular : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
    (X i).domain.regular
  kernelStart : ∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1
  time : ∀ i, (z i).time + 100 ≤ (X i).time
  smooth : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)
  heat : ∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s
  entropy : ∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)
  radius : ∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1
    (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
  static : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)
  fiber : ∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

theorem inv_ge (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) : 100 ≤ (δ i)⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) (h.pos i)]
  linarith [h.le i]

theorem start_add (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    splittingStart (z i).time (δ i) 1 + 100 ≤ (z i).time := by
  have := h.inv_ge i
  simp only [splittingStart, one_pow, mul_one]
  linarith

theorem start_lt (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    splittingStart (z i).time (δ i) 1 < (z i).time + 1 / 2 := by
  linarith [h.start_add i]

theorem slab (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆ (X i).domain.regular :=
  (Icc_subset_Icc le_rfl (by linarith)).trans (h.regular i)

variable [NeZero (Module.finrank ℝ E)]

/-- The row with its genuine kernel on the regular slab `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`, pole time
`zᵢ + 1/2` (`ClosedUnitRicciSource.atRegularPole`; the kernel agrees with the supplied one on
the common slab, `atRegularPole_kernel_eq`). -/
def poleSource (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    ClosedUnitRicciSource.{u} E :=
  (X i).atRegularPole (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) (h.start_lt i)
    (h.slab i)

theorem poleSource_slab (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    (h.poleSource i).HasRegularKernelSlab :=
  ⟨h.start_lt i, h.slab i⟩

/-- The entropy bound `𝒩_{pᵢ, zᵢ + 1/2}(1) ≥ -Y` at the new pole, for the regular-slab kernel:
the one non-structural field of the limit rows. -/
abbrev PoleEntropy (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) : Prop :=
  ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (h.poleSource i).kernel
    ((z i).time + 1 / 2 - 1) ((z i).time + 1 / 2) (p i)

/-- **The centred rows as limit rows pointed at `(pᵢ, zᵢ + 1/2)`** (paper time `0`, line 7107),
on `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`, with tolerance `(1/2 + δᵢ⁻¹)⁻¹`. Reducible, so that the row manifold
is reducibly `(X i).data.M`. -/
@[reducible] def limitRow (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := RealTimeInterval.closed (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2)
    (h.start_lt i).le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (h.poleSource i).isRicciFlowOn_kernelSlab (h.poleSource_slab i)
  K := (h.poleSource i).kernel
  kernel := (h.poleSource i).isEvolvingHeatKernelOn_kernelSlab (h.poleSource_slab i)
  p := p i
  T := (z i).time + 1 / 2
  tolerance := ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹
  tolerance_mem := by
    have h1 := h.start_add i
    exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  window := by
    have hw : splittingStart ((z i).time + 1 / 2)
        ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹ 1 =
        splittingStart (z i).time (δ i) 1 := by
      simp only [splittingStart, inv_inv, one_pow, mul_one]
      ring
    rw [hw]
    exact subset_rfl
  entropy := hent i

theorem limitRow_tolerance (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    (h.limitRow Y hent i).tolerance = (1 / 2 + (δ i)⁻¹)⁻¹ := by
  change ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹ = _
  simp only [splittingStart, one_pow, mul_one]
  congr 1
  ring

theorem limitRow_tolerance_tendsto (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) :
    Tendsto (fun i => (h.limitRow Y hent i).tolerance) atTop (𝓝 0) := by
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have h2 : Tendsto (fun i => 1 / 2 + (δ i)⁻¹) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hpos.inv_tendsto_nhdsGT_zero
  exact (tendsto_inv_atTop_zero.comp h2).congr fun i => (h.limitRow_tolerance Y hent i).symm

theorem limitRow_shiftStart (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    (h.limitRow Y hent i).shiftStart = -(1 / 2 + (δ i)⁻¹) := by
  change splittingStart 0 ((z i).time + 1 / 2 - splittingStart (z i).time (δ i) 1)⁻¹ 1 = _
  simp only [splittingStart, inv_inv, one_pow, mul_one]
  ring

end CentredPastRows

/-! ## Vocabulary -/

/-- Row points `x n` of `Z (φ (κ n))` at the shifted times `s n` converge within `C`, reindexed
along `κ`, to `q` (journal Definition 6.10). Verbatim the definition of
`LimitRowPointsConvergeWithin` (`ConeLimitRowLimitRowAdapterLimit.lean`), restated here so that
this file does not import that module's `NoncollapsedRFLimit*` dependencies. -/
def CentredLimitPointsConverge [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (Z (φ (κ n))).M) (q : R.flow.SpaceTime) : Prop :=
  ∃ xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime,
    (∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = x n) ∧
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) q xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map κ)) q xs o).point) ∅

/-- The curvature-radius floor `ρ` on the time-`(t - 1/8)` ball `B(p, R)` over the enlarged
past window `[t - 3/16, t - 1/32]` (the conclusion of `CentredPastEnlargedRadiusFloorStatement`
at one row). -/
def PastBallRadiusFloor (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t R ρ : ℝ) : Prop :=
  ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric (t - 1 / 8)) p x < ENNReal.ofReal R →
    ∀ s ∈ Icc (t - 1 / 8 - 1 / 16) (t - 1 / 8 + 3 / 32),
      ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x s

/-- `|Rm| ≤ η` on the time-`(t - 1/8)` ball `B(p, R)` over the enlarged past window (the
conclusion of `CentredPastEnlargedFlatUnderFloorStatement` at one row). -/
def PastBallCurvatureSmall (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t R η : ℝ) :
    Prop :=
  ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric (t - 1 / 8)) p x < ENNReal.ofReal R →
    ∀ s ∈ Icc (t - 1 / 8 - 1 / 16) (t - 1 / 8 + 3 / 32),
      Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤ η

/-! ## The children -/

/-- **Child 1 (adapter): the entropy bound at the forward pole `(p, T + 1/2)`** (Bamler III
line 7102, pointing at paper time `0`; Bamler I Corollary 5.11 and Proposition 9.5). There is a
universal `C₀` such that, if the flow is regular on `[s, T + 100]` with kernel slab from before
`s`, `s + 100 ≤ T`, `𝒩_{p,T}(T - s) ≥ -A` and `r_Rm(p, T) ≥ 1`, then the regular-slab kernel on
`[s, T + 1/2]` has `𝒩_{p, T + 1/2}(1) ≥ -(A + C₀)`. This is the only non-structural field of
`CentredPastRows.limitRow`: with it the rows are a `LimitRow` family pointed at `(pᵢ, zᵢ + 1/2)`.

*Why true (route).* Monotonicity in the scale: `𝒩_{p,T}(1/2) ≥ 𝒩_{p,T}(T - s) ≥ -A`. Corollary
5.11 (`pointedNashEntropy_comparison`) at reference time `T - 1/2` and comparison slice `T`,
with `R ≥ -n/(2(t - s))` (`ScalarLowerBound`), gives
`𝒩_{p,T+1/2}(1) ≥ 𝒩_{p,T}(1/2) - c(n) d_{W₁}^{g(T)}(δ_p, ν_{p,T+1/2;T}) - (n/2) log 2`; the
two-sided `r_Rm(p, T) ≥ 1` bounds `|Rm|` on `B_T(p, 1) × [T, T + 1]`, so Proposition 9.5
(`kernel_worldline_wasserstein_le`) bounds the `W₁` term. The kernels agree on the common slab
(`atRegularPole_kernel_eq`). Named proved sibling: `pastSliceEntropyShift`
(`PastSliceEntropyShiftProof.lean`, the same tools with the pole moved backward). Size: 200–300.

*Refute verdict (adversarial).* Not vacuous (static flat rows). `C₀` precedes the row, the
point and the times. Junk values: every time used lies in `[s, T + 1]`, inside the regular
binder; the conclusion reads the regular-slab kernel, which is a genuine heat kernel on
`[s, T + 1/2]`, not the supplied kernel outside its slab. The two-sided radius is needed (the
pole moves forward); without it the statement is false (a singularity just after `T`). -/
def CentredPoleForwardEntropyStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 → ∃ C₀ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (s T A : ℝ) (hsT : s < T + 1 / 2)
      (hJ : Icc s (T + 1 / 2) ⊆ X.domain.regular),
    X.kernelStart ≤ s → s + 100 ≤ T → Icc s (T + 100) ⊆ X.domain.regular →
    T + 100 ≤ X.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
    -(A + C₀) ≤ pointedNashEntropy X.data.S.base.metric
      (X.atRegularPole s (T + 1 / 2) hsT hJ).kernel (T + 1 / 2 - 1) (T + 1 / 2) p

/-- **Child 2: subsequential `𝔽`-limits of limit rows** (Bamler III lines 7101–7106,
Section `Sec_basic_limits`; Bamler II Corollary 7.5 and Theorem 7.6). Every subsequence of a
limit-row family with tolerances tending to zero has a further subsequence with a limit-row slab
limit.

*Why true (route).* Translate each row so that its pole time is `0`; the translated rows are
closed unit sources with a regular kernel slab `[-tolerance⁻¹, 0]` whose start tends to `-∞`,
so the proved `exists_kernelSlabPair_limit` (`ConeLimitRowCompactness.lean`) gives an
`𝔽`-limit along a subsequence, and the heterogeneous-equality transport of
`SplitStaticRows.isLimitRowSlabLimit` (`ConeLimitRowLimitRowAdapterLimit.lean`) turns it into
`IsLimitRowSlabLimit`. Size: 250–400 (the translation, as in `LimitRow.shiftMetric`, and the
transport congruences).

*Refute verdict (adversarial).* Generic and true for every family (the slab pairs are
`H_n`-concentrated; compactness needs no entropy bound). Quantifiers: the further subsequence
`κ` depends on `ψ`, which is exactly what the assembly uses. -/
def LimitRowSubseqSlabLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
        (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z (ψ ∘ κ) R o).flow)
          (Iic (0 : ℝ))),
        IsLimitRowSlabLimit Z (ψ ∘ κ) R C

/-- **Child 3: the Claim** (Bamler III lines 7110–7121). Along every `𝔽`-limit of the centred
limit rows, after passing to a further subsequence `κ`, the centres `(pᵢ, zᵢ)` (shifted time
`-1/2`) converge within `C` to a point `c₀(q₀, -1/2)` of a regular chart `c₀` of dimension `4`
whose times contain `(-3/2, 0)`: the unscathed two-sided neighbourhood
`P(x∞; √2, -T⁻, T⁺)`, `T⁻ < 2`, `T⁺ < 1`, read as a chart.

*Why true (route).* Bamler I Proposition 9.5 (`HKCenterConstantRmBound`) with
`r_Rm(pᵢ, zᵢ) ≥ 1` puts `H_n`-centres within `C√θ` of `pᵢ`; Bamler II
(`SYNConvParabNbhd`) makes `P(z; √1.9, -1.9)` unscathed with `|Rm| ≤ 2`; letting `θ → 0` gives
`x∞ ∈ ℛ_{-1}` (paper time) and the limit; `SYNConvParabNbhd` again gives the two-sided
unscathed neighbourhood, which `UnscathedChartRealizationK` (`ChartRealization.lean`) turns
into a regular chart; its dimension is `4` by `limitRowStarDim`. Proved producers to reuse:
`kernel_worldline_wasserstein_le`, `LimitRowRegularScaleSubconvergeStatement` /
`limitRowRegularScaleLimitSlice` (limits of regular-scale row points lie in `ℛ`). Size: 300–450.

*Refute verdict (adversarial).* Not vacuous. Subsequence: `κ` is chosen after `(φ, R, C)` and
the claim is only along `φ ∘ κ`, as in the paper. Junk values: `r_Rm(pᵢ, zᵢ)` is read in the
row's full domain, which is regular on `[zᵢ - δᵢ⁻¹, zᵢ + 100]`; the chart times `(-3/2, 0)` are
open, matching unscathedness for every `T⁻ < 2`, `T⁺ < 1` (no closed-end survival is
claimed). The future side up to shifted time `0` uses only the two-sided radius at the
centre. -/
def CentredLimitCentreClaimStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
        (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩))

/-- **Child 4: the splitting maps converge on `ℛ_{(-∞,-1)}`** (Bamler III lines 7125–7131,
`Thm_limit_from_strong_splitting`, identities `eq_y_infty_identities`). On every regular chart of
dimension `4` of an `𝔽`-limit of the centred limit rows, at every chart time before shifted
time `-1/2` (paper time `-1`), there are two smooth functions with orthonormal gradients and
vanishing Hessians.

*Why true (route).* Change of base point (`SYNChangeBaseConv`, line 7125): the rows pointed at
`(pᵢ, zᵢ)` (the same rows, `CentredPastRows.limitRow` with pole time `zᵢ` and tolerance `δᵢ`)
`𝔽`-converge to the restriction of the limit to shifted times `< -1/2`. The engine
`LimitRowSliceEngineStatement` gives `SliceConvergence` onto the chart slice, and the frozen
`LimitFromStrongSplittingStatement` with `k = 2` and the strong splitting maps
`splittingLinearAction Bᵢ (poleShiftedCoordinates yᵢ zᵢ pᵢ)` gives `y∞` with the identities.
Size: 250–400 (base change bookkeeping and the kernel identification on the slab).

*Refute verdict (adversarial).* Not vacuous. Quantifiers: one `y∞` per chart slice, as in
`LimitFromStrongSplittingStatement` (no global compatibility claimed). Junk values: the times
are `< -1/2` (row times `< zᵢ`), inside the splitting window; the statement is about the limit
chart only. No staticity or flatness is claimed here. -/
def CentredLimitPastSplittingStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (c : R.flow.RegularChart) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))]
      (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∃ yinf : Fin 2 → c.Carrier → ℝ, (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        (∀ a b q, (c.metric s).inner q (gradientFun (c.metric s) (yinf a) q)
          (gradientFun (c.metric s) (yinf b) q) = if a = b then 1 else 0) ∧
        (∀ a q, hessTensorAt (c.metric s) (yinf a) q = 0)

/-- **Child 5: `Ric ≡ 0` on `ℛ_{(-∞,-1)}`** (Bamler III line 7136, `Thm_limit_from_static`).
On every regular chart of an `𝔽`-limit of the centred limit rows, every chart slice before
shifted time `-1/2` is Ricci flat.

*Why true (route).* `Thm_limit_from_static` with `WA(Δ = 2)` (`WorkingAssumptionStatement E 2`)
and the scale-normalized staticity `IsScaleNormalizedAlmostStatic … zᵢ δᵢ 1 pᵢ` (at `r = 1`;
no literal `IsAlmostStatic` at another scale is used): the limit restricted to times before
the static point is static, so `Ric ≡ 0` there. Size: beyond 400 if `Thm_limit_from_static` is
not yet a named producer; with it, 150–300 (base change as in child 4).

*Refute verdict (adversarial).* Not vacuous. Junk values: only limit chart slices at shifted
times `< -1/2` are read; the staticity binder is scale-normalized at `r = 1`, matching
`CentredPastRows.static`. Quantifier order: for every chart and slice, no subsequence. -/
def CentredLimitPastRicciFlatStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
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
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
      ∀ q, metricRicciAt (c.metric s) q = 0

/-- **Child 6: Ricci flat with `d - 2` parallel coordinates is flat** (generic Riemannian
geometry; Bamler III line 7136, "`Ric ≡ 0`, which implies `Rm ≡ 0`"). On a `d`-manifold, `d - 2`
smooth functions with orthonormal gradients and vanishing Hessians together with `Ric = 0` force
`Rm = 0`.

*Why true (route).* As in the proved `splitFlatness` (`LimitFromStrongSplittingFlat.lean`): the
Ricci identity gives `Rm(·, ·)∇y_a = 0`, so by the symmetries `Rm(X, Y, Z, W) = 0` as soon as one
slot is a `∇y_a`; complete the `∇y_a` by an orthonormal pair `e₁, e₂`; the only remaining
component is `Rm(e₁, e₂, e₂, e₁) = Ric(e₁, e₁) = 0`. Size: 150–250.

*Refute verdict (adversarial).* True for every `d ≥ 2` (for `d = 2`, `k = 0`: Ricci flat
surfaces are flat). Pointwise, no completeness needed. Not vacuous (`ℝ²` × flat). -/
def TwoSplitRicciFlatFlatnessStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (N : Type u)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (k : ℕ), k + 2 = d →
    ∀ yinf : Fin k → N → ℝ, (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
    (∀ a b z, g.inner z (gradientFun g (yinf a) z) (gradientFun g (yinf b) z) =
      if a = b then 1 else 0) →
    (∀ a z, hessTensorAt g (yinf a) z = 0) →
    (∀ z, metricRicciAt g z = 0) → ∀ z, metricRm04At g z = 0

/-- **Child 7: the complete flat component through the centre's worldline** (Bamler III
lines 7138–7146). Given flatness of every dimension-`4` chart slice before shifted time `-1/2`
and the Claim's chart `c₀` with the centres converging to `c₀(q₀, -1/2)`, there is a regular
chart `c` of dimension `4` whose times contain `(-3/4, -1/2)` (the paper's `(-3/2, -1)`), with a
time-independent metric there whose balls of every radius are relatively compact (completeness:
`c` is the constant flow on a complete flat `ℝ⁴/Γ`), and which contains the worldline point
`c₀(q₀, -5/8)`.

*Why true (route).* `Σ∞ = y∞⁻¹(0) ∩ ℛ_{-1}` contains `x∞` and is totally geodesic and flat
(line 7140); by the implicit function theorem its points are limits of points of the fibers
`Σᵢ` (line 7141), so the fiber floor `IntrinsicFiberFloorAt … Dᵢ`, `Dᵢ → ∞`, passes to the limit
(`SYNChangeBaseConv`): the component `Σ⁰∞` is complete and survives over paper times
`(-3/2, -1/2)` (line 7142). Prop 16.1 gives the global product `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ²` (line
7131); the flow of `Σ⁰∞` is `ℛ'⁰ × {0}`, `ℛ'⁰` a component of `ℛ'_{(-3/2,-1)}` which is a constant
flow on a quotient of `ℝ²`; so the component through the worldline is the constant flow on a
complete flat `ℝ⁴/Γ` (lines 7143–7146), which is a regular chart. The injectivity/size scale of
the capture is this completeness. Size: beyond 400 (the fiber limit and the component
identification); next split, at the same binders: (7a) `Σ⁰∞` complete and surviving, (7b) the
component is `Σ⁰∞ × ℝ²` with constant metric.

*Refute verdict (adversarial).* Not vacuous (flat `ℝ⁴` rows). Junk values: only limit chart
data at shifted times in `(-3/4, -1/2)` and the Claim's convergence are read; the fiber floor is
the row binder at time `zᵢ`. Quantifier order: `c` depends on the `𝔽`-limit and the Claim's
data, not on `i`. The window `(-3/4, -1/2)` is open, so no survival beyond the paper's interval
is claimed; `-5/8` lies in it and in `(-3/2, 0)`. No future-side flatness is claimed. -/
def CentredLimitFlatComponentStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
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
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-5 / 8 : ℝ) ∈ c.times)
      (hq' : (-5 / 8 : ℝ) ∈ c₀.times), c.dim = 4 ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times ∧
      (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ s' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        c.metric s = c.metric s') ∧
      (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
        IsCompact (closure (riemannianBallOf (c.metric s) q' r))) ∧
      c.toSpaceTime (q, ⟨-5 / 8, hq⟩) = c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩)

/-- **Child 8: convergence along a regular worldline** (generic; Bamler II Theorem 9.31,
journal 9.21: smooth convergence on `ℛ` with `ψᵢ^* ∂_t → ∂_t`, compatible with `C`). If row
points `xₙ` at shifted time `t` converge within `C` to `c(q, t)` and the segment `[t', t]` of
the worldline of `q` lies in the interior of the chart times, then the same row points at the
earlier shifted time `t'` converge within `C` to `c(q, t')`.

*Why true (route).* The worldline segment is a compact subset of `ℛ`; the smooth convergence
maps `ψᵢ` are time-preserving with `ψᵢ^* ∂_t → ∂_t`, so the static row worldline of `xₙ` stays
`C⁰`-close to `ψᵢ` of the chart worldline, and convergence within `C` of regular points is
`ψᵢ⁻¹`-convergence (Theorem 9.31(c)). Producers: `LimitRow.windowRegularChart_worldline`,
`tendsto_edist_of_worldline` (`LimitRowWindowSmoothRadius.lean`). Size: 200–350.

*Refute verdict (adversarial).* The binder `shiftStart ≤ t'` makes the row points at time `t'`
exist for every `n` (without it the conclusion fails for early rows). The interior binder
excludes a closed end of the chart times, where no two-sided convergence is available. Not
vacuous. -/
def LimitRowWorldlineTransportStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ n, (Z (φ (κ n))).M) (c : R.flow.RegularChart)
        (q : c.Carrier) (t t' : ℝ) (ht : t ∈ c.times) (ht' : t' ∈ c.times),
        t' ≤ t → Icc t' t ⊆ interior c.times → (∀ n, (Z (φ (κ n))).shiftStart ≤ t') →
        CentredLimitPointsConverge C κ (fun _ => t) x (c.toSpaceTime (q, ⟨t, ht⟩)) →
        CentredLimitPointsConverge C κ (fun _ => t') x (c.toSpaceTime (q, ⟨t', ht'⟩))

/-- **Child 9: capture of the past balls and transfer back** (Bamler III lines 7143–7146 with
Bamler II Theorem 9.31). Given the complete flat chart `c` of child 7 over `(-3/4, -1/2)` and the
convergence of the past centres `(pᵢ, zᵢ - 1/8)` (shifted time `-5/8`) to `c(q, -5/8)`: for every
`R` there is `ρ > 0` with eventually `r_Rm ≥ ρ` on the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` over the
enlarged past window, and for every `R`, `η > 0`, eventually `|Rm| ≤ η` there.

*Why true (route).* The closed `g_c`-ball `B̄(q, R + 1)` is compact (completeness). Theorem 9.31
gives almost-isometric time-preserving maps from a neighbourhood of `B̄(q, R + 1) × [-11/16,
-17/32]` into the rows with `C^∞` convergence of the pulled-back flows to the constant flat one;
their images contain `pᵢ` up to `o(1)`; a first-exit argument along row curves from `pᵢ` of
length `< R` (rows are connected) puts `B(pᵢ, R)` at time `zᵢ - 1/8` inside the image, and the
static worldlines keep it there over the window. There `|Rm| → 0` uniformly, and
`|Rm| ≤ ρ⁻²` on parabolic balls of radius `ρ < 1/32` in the image, which lie inside
`(-3/4, -1/2)` and inside the regular row domain. Producers:
`LimitRow.windowRegularChart_ball_capture` (`LimitRowLocalChartsRadiusCapture.lean`),
`LimitRowSliceEngineStatement`. Size: 300–450.

*Refute verdict (adversarial).* Not vacuous. Junk values: the row binder `h.regular` covers
`[zᵢ - δᵢ⁻¹, zᵢ + 100]`, containing every parabolic ball used, so `r_Rm` and `rm04` are those of
the genuine flow. Quantifier order: `ρ` depends on `R` only, before `n`; the conclusion is along
`φ ∘ κ` only (subsequence), which the assembly upgrades. The window `[-11/16, -17/32]` is a
compact subset of the open `(-3/4, -1/2)`, so the margins `1/16`, `1/32` bound `ρ²`. -/
def CentredLimitBallCaptureStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-5 / 8 : ℝ) ∈ c.times), c.dim = 4 → Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ s' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
      c.metric s = c.metric s') →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
      IsCompact (closure (riemannianBallOf (c.metric s) q' r))) →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ q', metricRm04At (c.metric s) q' = 0) →
    CentredLimitPointsConverge C κ (fun _ => -5 / 8) (fun n => p (φ (κ n)))
      (c.toSpaceTime (q, ⟨-5 / 8, hq⟩)) →
    (∀ Rb : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop,
      PastBallRadiusFloor (X (φ (κ n))) (p (φ (κ n))) (z (φ (κ n))).time Rb ρ) ∧
    (∀ Rb η : ℝ, 0 < η → ∀ᶠ n in atTop,
      PastBallCurvatureSmall (X (φ (κ n))) (p (φ (κ n))) (z (φ (κ n))).time Rb η)

/-! ## Subsequence principles -/

/-- If every subsequence has a further subsequence along which `P` holds eventually, then `P`
holds eventually. -/
theorem eventually_of_forall_subseq {P : ℕ → Prop}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∀ᶠ n in atTop, P (ψ (κ n))) :
    ∀ᶠ i in atTop, P i := by
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨κ, -, hκ⟩ := h ψ hψ
  obtain ⟨n, hn⟩ := hκ.exists
  exact hbad (κ n) hn

/-- If every subsequence has a further subsequence along which `Q ρ` holds eventually for some
`ρ > 0`, and `Q` is antitone in `ρ`, then one `ρ > 0` works eventually along the whole
sequence. -/
theorem exists_eventually_of_forall_subseq {Q : ℝ → ℕ → Prop}
    (hmono : ∀ ρ ρ' : ℝ, ∀ i, ρ' ≤ ρ → Q ρ i → Q ρ' i)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, Q ρ (ψ (κ n))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, Q ρ i := by
  by_contra hnot
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop, ¬ Q (1 / ((k : ℝ) + 1)) i := fun k =>
    not_eventually.mp fun hk => hnot ⟨_, by positivity, hk⟩
  obtain ⟨ψ, hψ, hbad⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨κ, hκ, ρ, hρ, hev⟩ := h ψ hψ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (hκ.tendsto_atTop.eventually_ge_atTop N)).exists
  apply hbad (κ n)
  refine hmono ρ _ _ ?_ hn1
  have hNk : (N : ℝ) ≤ κ n := by exact_mod_cast hn2
  have hlt : 1 / ρ < (κ n : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hρ, mul_comm] at hlt
  rw [div_le_iff₀ (by positivity)]
  exact hlt.le

/-! ## Flatness of the past regular part over children 4, 5 and 6 -/

/-- **`Rm ≡ 0` on dimension-`4` chart slices before shifted time `-1/2`**, over children 4, 5
and 6. -/
theorem centredLimit_pastFlat_of_children [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) (hWA : WorkingAssumptionStatement.{u} E 2)
    (hsplit : CentredLimitPastSplittingStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hflat : TwoSplitRicciFlatFlatnessStatement.{u})
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) {Y : ℝ} (hent : h.PoleEntropy Y)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) :
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0 := by
  intro c s hs hs' hcd q
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hcd]; norm_num⟩
  obtain ⟨yinf, hsm, hgr, hhe⟩ :=
    hsplit hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' hcd
  exact hflat c.dim c.Carrier (c.metric s) 2 (by omega) yinf hsm hgr hhe
    (hric hdim hWA A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs') q

/-! ## The shared core: along a further subsequence of every subsequence -/

/-- **Every subsequence has a further subsequence with the floor and the flatness**, over the
children. -/
theorem centredLimit_subseq_of_children [NeZero (Module.finrank ℝ E)]
    (hP161 : EpsRegCodimTwoDomainStatement.{u} E) (hdim : Module.finrank ℝ E = 4)
    (hWA : WorkingAssumptionStatement.{u} E 2)
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hsplit : CentredLimitPastSplittingStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hflat : TwoSplitRicciFlatFlatnessStatement.{u})
    (hcomp : CentredLimitFlatComponentStatement.{u} E)
    (hwl : LimitRowWorldlineTransportStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) {Y : ℝ} (hent : h.PoleEntropy Y)
    (ψ₀ : ℕ → ℕ) (hψ₀ : StrictMono ψ₀) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      (∀ Rb : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop,
        PastBallRadiusFloor (X (ψ₀ (κ n))) (p (ψ₀ (κ n))) (z (ψ₀ (κ n))).time Rb ρ) ∧
      (∀ Rb η : ℝ, 0 < η → ∀ᶠ n in atTop,
        PastBallCurvatureSmall (X (ψ₀ (κ n))) (p (ψ₀ (κ n))) (z (ψ₀ (κ n))).time Rb η) := by
  have htol := h.limitRow_tolerance_tendsto Y hent
  obtain ⟨κ₁, hκ₁, R, C, hlim⟩ := hcpt Y (h.limitRow Y hent) htol ψ₀ hψ₀
  obtain ⟨κ₂, hκ₂, c₀, q₀, hq₀, hc₀d, hc₀t, hconv⟩ :=
    hclaim hdim A X e y w T₀ L z p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim
  have hRm := centredLimit_pastFlat_of_children hdim hWA hsplit hric hflat h hent hlim
  obtain ⟨c, q, hq, hq', hcd, hct, hconst, hcpl, heq⟩ :=
    hcomp hP161 hdim A X e y w T₀ L z p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim hRm κ₂ hκ₂ c₀ q₀
      hq₀ hc₀d hc₀t hconv
  have hint : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c₀.times := by
    refine fun s hs => interior_mono hc₀t ?_
    rw [isOpen_Ioo.interior_eq]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hstart : ∀ n, (h.limitRow Y hent ((ψ₀ ∘ κ₁) (κ₂ n))).shiftStart ≤ -5 / 8 := by
    intro n
    rw [h.limitRow_shiftStart]
    have := h.inv_ge ((ψ₀ ∘ κ₁) (κ₂ n))
    linarith
  have hconv' := hwl Y (h.limitRow Y hent) htol (ψ₀ ∘ κ₁) R C hlim κ₂ hκ₂
    (fun n => p ((ψ₀ ∘ κ₁) (κ₂ n))) c₀ q₀ (-1 / 2) (-5 / 8) hq₀ hq' (by norm_num) hint hstart
    hconv
  rw [← heq] at hconv'
  obtain ⟨hfl, hsm⟩ := hcap hdim A X e y w T₀ L z p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim κ₂ hκ₂
    c q hq hcd hct hconst hcpl (fun s hs q' => hRm c s (hct hs) hs.2 hcd q') hconv'
  exact ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, hfl, hsm⟩

/-! ## The assemblies -/

/-- **`CentredPastEnlargedRadiusFloorStatement` over the children.** Child 1 gives the entropy
budget `A + C₀` of the limit rows; along every subsequence, children 2–9 give a further
subsequence with a floor; the antitone subsequence principle gives one floor for the whole
sequence. -/
theorem centredPastEnlargedRadiusFloor_of_children
    (hadapt : CentredPoleForwardEntropyStatement.{u} E)
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hsplit : CentredLimitPastSplittingStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hflat : TwoSplitRicciFlatFlatnessStatement.{u})
    (hcomp : CentredLimitFlatComponentStatement.{u} E)
    (hwl : LimitRowWorldlineTransportStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E) :
    CentredPastEnlargedRadiusFloorStatement.{u} E := by
  intro hP161 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsp hstat hfib Rb
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have h : CentredPastRows A X e y w T₀ L z p B δ D :=
    ⟨hδ, hδ0, hδ', hD, hB, hreg, hks, hkt, hy, hyh, hN, hrad, hsp, hstat, hfib⟩
  obtain ⟨C₀, hC₀⟩ := hadapt hdim
  have hent : h.PoleEntropy (A + C₀) := fun i =>
    hC₀ (X i) (p i) _ _ A (h.start_lt i) (h.slab i) (hks i) (h.start_add i) (hreg i) (hkt i)
      (hN i) (hrad i)
  refine exists_eventually_of_forall_subseq
    (Q := fun ρ i => PastBallRadiusFloor (X i) (p i) (z i).time Rb ρ)
    (fun ρ ρ' i hρ hQ x hx s hs => (ENNReal.ofReal_le_ofReal hρ).trans (hQ x hx s hs))
    (fun ψ₀ hψ₀ => ?_)
  obtain ⟨κ, hκ, hfl, -⟩ := centredLimit_subseq_of_children hP161 hdim hWA hcpt hclaim hsplit
    hric hflat hcomp hwl hcap h hent ψ₀ hψ₀
  obtain ⟨ρ, hρ, hev⟩ := hfl Rb
  exact ⟨κ, hκ, ρ, hρ, hev⟩

/-- **`CentredPastEnlargedFlatUnderFloorStatement` over the children.** As above, with the
smallness clause of child 9 and the plain subsequence principle. The given floor is not
needed: capture already places the balls in the flat component. -/
theorem centredPastEnlargedFlatUnderFloor_of_children
    (hadapt : CentredPoleForwardEntropyStatement.{u} E)
    (hcpt : LimitRowSubseqSlabLimitStatement.{u} E)
    (hclaim : CentredLimitCentreClaimStatement.{u} E)
    (hsplit : CentredLimitPastSplittingStatement.{u} E)
    (hric : CentredLimitPastRicciFlatStatement.{u} E)
    (hflat : TwoSplitRicciFlatFlatnessStatement.{u})
    (hcomp : CentredLimitFlatComponentStatement.{u} E)
    (hwl : LimitRowWorldlineTransportStatement.{u} E)
    (hcap : CentredLimitBallCaptureStatement.{u} E) :
    CentredPastEnlargedFlatUnderFloorStatement.{u} E := by
  intro hP161 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsp hstat hfib Rb _ρ _hρ _hfl η hη
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have h : CentredPastRows A X e y w T₀ L z p B δ D :=
    ⟨hδ, hδ0, hδ', hD, hB, hreg, hks, hkt, hy, hyh, hN, hrad, hsp, hstat, hfib⟩
  obtain ⟨C₀, hC₀⟩ := hadapt hdim
  have hent : h.PoleEntropy (A + C₀) := fun i =>
    hC₀ (X i) (p i) _ _ A (h.start_lt i) (h.slab i) (hks i) (h.start_add i) (hreg i) (hkt i)
      (hN i) (hrad i)
  refine eventually_of_forall_subseq
    (P := fun i => PastBallCurvatureSmall (X i) (p i) (z i).time Rb η) (fun ψ₀ hψ₀ => ?_)
  obtain ⟨κ, hκ, -, hsm⟩ := centredLimit_subseq_of_children hP161 hdim hWA hcpt hclaim hsplit
    hric hflat hcomp hwl hcap h hent ψ₀ hψ₀
  exact ⟨κ, hκ, hsm Rb η hη⟩

end RicciFlow.Bamler.Structure
