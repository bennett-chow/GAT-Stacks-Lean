/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness

/-! # The past splitting of the centred limit, over the engine and one base-change child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`, `Thm_limit_from_strong_splitting`, `eq_y_infty_identities`).
Units and pointing as in `CentredPastFlatLimitAdapterChildren.lean`: the forward rows
`CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)`, so the centre `(pᵢ, zᵢ)` sits at
shifted time `-1/2`.

The frozen `CentredLimitPastSplittingStatement` is closed here by
`centredLimitPastSplitting_of_children`.

## Route

* `CentredPastRows.splitRow`: the same rows (same manifold, solution, slab and regular-slab
  kernel as `limitRow`) pointed at `(pᵢ, zᵢ)` with tolerance `δᵢ` (paper line 7123). Its entropy
  field `𝒩_{pᵢ,zᵢ}(1) ≥ -A` is proved (`splitRow_entropy`: kernel agreement on the slab and
  monotonicity of `𝒩` in the scale), and the row splitting binder transfers to it
  (`splitRow_split`: strong splitting depends on the kernel only through the conjugate
  measures of the pole on the band, which agree on the slab).
* `CentredPastRows.baseSlice`: a `SliceConvergence` of the forward rows at shifted time `s`
  becomes one of the split rows at time `s + 1/2` (the same row times `zᵢ + 1/2 + s`), given
  the conjugate-kernel floor at the new pole on chart images. Proved: every field except the
  floor is the same field read at the same time.
* The proved `limitFromStrongSplitting` (`HamiltonChartAssembly.lean`, Theorem 15.50) with
  `k = 2` then gives `y∞` with the identities.

## Children

* `LimitRowSliceEngineStatement E` (named binder; frozen in `RegularPartEngineRow.lean`, closed
  over three children in `RegularPartSliceEngine.lean`, another lane's open node): the forward
  rows converge smoothly on each regular chart slice.
* `CentredBaseKernelFloorStatement E` (new, this file): the base-change kernel floor.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- The regular-slab kernel at the forward pole agrees with the supplied kernel at the pole
`(pᵢ, zᵢ)` at every earlier slab time. -/
theorem poleSource_kernel_eq (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) {s : ℝ}
    (hs : splittingStart (z i).time (δ i) 1 ≤ s) (hsz : s < (z i).time) (q : (X i).data.M) :
    (h.poleSource i).kernel (p i) (z i).time q s = (X i).kernel (p i) (z i).time q s :=
  (X i).atRegularPole_kernel_eq _ _ (h.start_lt i) (h.slab i) (h.kernelStart i)
    (by linarith [h.time i]) hs hsz (by linarith) (p i) q

/-- **`𝒩_{pᵢ,zᵢ}(1) ≥ -A` for the regular-slab kernel.** -/
theorem splitRow_entropy (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) :
    -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.poleSource i).kernel
      ((z i).time - 1) (z i).time (p i) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hJ := h.slab i
  have h100 := h.start_add i
  have hK : IsEvolvingHeatKernel (X i).data.S.family.metric (splittingStart (z i).time (δ i) 1)
      ((z i).time + 1 / 2) (h.poleSource i).kernel := (h.poleSource i).isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.carrier := hJ.trans (X i).domain.regular_subset
  -- the entropy binder, for the regular-slab kernel
  have hN : -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.poleSource i).kernel
      (splittingStart (z i).time (δ i) 1) (z i).time (p i) := by
    rw [pointedNashEntropy_eq_of_kernel_row_eq (X i).data.S.base.metric
      (fun q => h.poleSource_kernel_eq i le_rfl (by linarith) q)]
    exact h.entropy i
  -- monotonicity in the scale at the pole `zᵢ`
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    (by linarith : (z i).time ≤ (z i).time + 1 / 2)
    (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn (p i)
  have hmono := hm
    (show (1 : ℝ) ∈ Ioc 0 ((z i).time - splittingStart (z i).time (δ i) 1) from
      ⟨one_pos, by linarith⟩)
    (show (z i).time - splittingStart (z i).time (δ i) 1 ∈
      Ioc 0 ((z i).time - splittingStart (z i).time (δ i) 1) from ⟨by linarith, le_rfl⟩)
    (by linarith)
  simp only [sub_sub_cancel] at hmono
  exact hN.trans hmono

/-- **The centred rows pointed at the static point `(pᵢ, zᵢ)`** (paper line 7123), with
tolerance `δᵢ`, on the same slab and with the same regular-slab kernel as `limitRow`. -/
@[reducible] def splitRow (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) : LimitRow.{u} E A where
  M := (X i).data.M
  D := (h.limitRow Y hent i).D
  S := (h.limitRow Y hent i).S
  interval := (h.limitRow Y hent i).interval
  regular := (h.limitRow Y hent i).regular
  flow := (h.limitRow Y hent i).flow
  K := (h.limitRow Y hent i).K
  kernel := (h.limitRow Y hent i).kernel
  p := p i
  T := (z i).time
  tolerance := δ i
  tolerance_mem := ⟨h.pos i, by linarith [h.le i]⟩
  window := Icc_subset_Icc le_rfl (by linarith)
  entropy := h.splitRow_entropy i

/-- **The row splitting binder, for the split rows.** -/
theorem splitRow_split (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ)
    (hent : h.PoleEntropy Y) (i : ℕ) :
    IsStrongSplittingMap (h.splitRow Y hent i).S.base.metric (h.splitRow Y hent i).K
      (h.splitRow Y hent i).T (h.splitRow Y hent i).tolerance 1 (h.splitRow Y hent i).p
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))) := by
  refine (h.split i).of_conjugateKernelMeasure_eq fun t ht => ?_
  have hend : splittingEnd (z i).time (δ i) 1 < (z i).time := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith [h.pos i]
  exact (conjugateKernelMeasure_eq_of_kernel_row_eq _
    fun q => (h.poleSource_kernel_eq i ht.1 (ht.2.trans_lt hend) q).symm)

/-- **A slice convergence of the forward rows at shifted time `s` is one of the split rows at
time `s + 1/2`**, given the kernel floor at the new pole on the chart images. -/
def baseSlice (h : CentredPastRows A X e y w T₀ L z p B δ D) {Y : ℝ} {hent : h.PoleEntropy Y}
    {φ : ℕ → ℕ} {s : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (Lc : SliceConvergence (h.limitRow Y hent) φ s g)
    (hden : ∀ K : Set N, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.poleSource (φ i)).kernel (p (φ i)) (z (φ i)).time (Lc.chart i x)
          ((z (φ i)).time + (s + 1 / 2) + σ)) :
    SliceConvergence (h.splitRow Y hent) φ (s + 1 / 2) g where
  domain := Lc.domain
  domain_open := Lc.domain_open
  exhausts := Lc.exhausts
  chart := Lc.chart
  chart_smooth := Lc.chart_smooth
  chart_injOn := Lc.chart_injOn
  metric_converges := by
    intro c hc K hKc hK q
    have ht : ∀ i, (z (φ i)).time + (s + 1 / 2) = (z (φ i)).time + 1 / 2 + s := fun i => by
      ring
    have hL := Lc.metric_converges c hc K hKc hK q
    simp only [ht]
    exact hL
  radius_lower := by
    intro K hK
    obtain ⟨r, hr, hev⟩ := Lc.radius_lower K hK
    refine ⟨r, hr, hev.mono fun i hi x hx => ?_⟩
    have ht : (z (φ i)).time + (s + 1 / 2) = (z (φ i)).time + 1 / 2 + s := by ring
    have hx' := hi x hx
    change ENNReal.ofReal r ≤ curvatureRadius _ _ ((z (φ i)).time + 1 / 2 + s) at hx'
    change ENNReal.ofReal r ≤ curvatureRadius _ _ ((z (φ i)).time + (s + 1 / 2))
    rw [ht]
    exact hx'
  density_lower := hden

end CentredPastRows

/-! ## The child -/

/-- **Child: the conjugate-kernel floor at the static point on chart images** (Bamler III
lines 7123–7125, `SYNChangeBaseConv`; Bamler II Theorem 9.31 (journal 9.21); Bamler I
Theorems 7.1–7.4 and Proposition 9.5). Along an `𝔽`-limit of the forward rows, for every
regular chart `c`, chart time `s < -1/2` and slice convergence `Lc` of the forward rows onto
`(c.Carrier, c.metric s)`: on chart images of a compact set, over a short window around the row
time `zᵢ + 1/2 + s`, the conjugate heat kernel based at the static point `(pᵢ, zᵢ)` is bounded
below. This is the `density_lower` field of the slice convergence of the split rows
(`CentredPastRows.baseSlice`); every other field is inherited from `Lc`.

*Why true (route).* `Lc.density_lower` and `Lc.radius_lower` give `K(pᵢ, zᵢ + 1/2; x, t) ≥ c`
and `r_Rm(x, t) ≥ r` at the chart images `x`, `t = zᵢ + 1/2 + s + σ`. By the Gaussian upper
bound (Bamler I Theorem 7.4) and the entropy bound `hent`, such `x` lie within a bounded
`d_t`-distance of an `H_n`-centre of `(pᵢ, zᵢ + 1/2)`. The two-sided `r_Rm(pᵢ, zᵢ) ≥ 1` and
Proposition 9.5 bound `d_{W₁}(δ_{pᵢ}, ν_{pᵢ, zᵢ+1/2; zᵢ})`, so by `W₁`-monotonicity the
`H_n`-centres at time `t` of the two poles are a bounded distance apart. The entropy at
`(pᵢ, zᵢ)` is bounded (`splitRow_entropy`), and the gap `zᵢ - t = -(s + 1/2) - σ` is bounded
below once `η < -(s + 1/2)/2`. The local kernel lower bound at a point of curvature radius
`≥ r` within bounded distance of a centre (Bamler I §7–§9, as in the forward rows' own
`density_lower`) then gives the floor. In the limit this is the positivity of the base-changed
kernel `K(x∞; ·)` on `ℛ_{s}` (`SYNChangeBaseConv`, paper line 7123; Bamler II Theorem 9.31).
Size: beyond 400 (the row-level kernel lower bound is not a named producer).

*Refute verdict (adversarial).* Not vacuous (static flat rows: both kernels are Euclidean
Gaussians and the floor is explicit). Junk values: the kernel read is the regular-slab kernel
`(h.poleSource i).kernel`, a genuine heat kernel on `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`, which equals the
supplied kernel at the pole `zᵢ` (`poleSource_kernel_eq`); the times read lie in the slab and
before `zᵢ` for small `η` and large `i` (`δᵢ⁻¹ → ∞`), and the conclusion is only eventual.
Quantifiers: `η` and `κ` depend on `K` (and on `Lc`, `s`), not on `i`. The statement is for every
`Lc`, not only the engine's; the route uses only `Lc`'s own fields and row facts. Risk: the
truth of the limit picture uses that the base-changed kernel is positive on every component of
`ℛ_s` met by a chart; the frozen target relies on the same (paper line 7131 asserts the
splitting on all of `ℛ_{(-∞,-1)}`). -/
def CentredBaseKernelFloorStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        κ ≤ (h.poleSource (φ i)).kernel (p (φ i)) (z (φ i)).time (Lc.chart i x)
          ((z (φ i)).time + (s + 1 / 2) + σ)

/-! ## The closure -/

/-- **`CentredLimitPastSplittingStatement` over the slice engine and the kernel floor.** -/
theorem centredLimitPastSplitting_of_children
    (hG : LimitRowSliceEngineStatement.{u} E)
    (hD : CentredBaseKernelFloorStatement.{u} E) :
    CentredLimitPastSplittingStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c _ s hs hs' hcd
  obtain ⟨-, ⟨Lc⟩⟩ := hG Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C
    hlim c s hs (by linarith)
  have L1 := h.baseSlice Lc
    (hD hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' Lc)
  obtain ⟨ψ, -, yinf, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := 2)
    (by omega) A (h.splitRow Y hent)
    (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
    h.tendsto (h.splitRow_split Y hent) φ hlim.1 (s + 1 / 2) (by linarith) c.dim c.Carrier
    (c.metric s) (by omega) L1
  exact ⟨yinf, hcl.1, hgr, hhe⟩

end RicciFlow.Bamler.Structure
