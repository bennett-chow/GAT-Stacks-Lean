/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.TwoSplitRicciFlatFlatnessProof
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic

/-! # Child 2 of (3A): the regular part of an `𝔽`-limit of the rows is flat

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 and 7293; Theorem 15.60 (`Thm_limit_from_static`) and Theorem 15.50
(`Thm_limit_from_strong_splitting`).

`weakBckwdsDevFlatLimitCharts` proves the frozen `WeakBckwdsDevFlatLimitChartsStatement`
(`WeakBckwdsDevForwardSlabChildren.lean`) with no hypotheses, over three named children, all
proved here from existing producers:

* **(2a) `weakBckwdsDevLimitRicciFlat`: `Ric = 0` at every chart time `s < 0` of every chart
  point in the interior of the chart times.** The rows are `εᵢ`-static at scale `1`
  (`IsScaleNormalizedAlmostStatic`, which forces `εᵢ < 1`), so the split rows below are
  `IsAlmostStatic` at their tolerance and the Ricci energy vanishes
  (`thm1560RicciEnergyVanishes_of_static`). The window `Ioo (s - 1) 0` has its `Setting`
  (`IsLimitRowSlabLimit.exists_setting_restrict`), and Theorem 15.60 (1)
  (`thm1560RicciFlat_of_localCharts_closed` with `limitRowLocalChartsAlong_glue`) gives `Ric = 0`
  on `ℛ_{(s-1, 0)}`. This is local: no worldline persistence, no static chart over a whole
  window and no `ℛ = ℛ*` is used.
* **(2b) `weakBckwdsDevLimitParallelSplit`: `n - 2` functions with orthonormal gradients and
  zero Hessians on every chart slice at a time `s < 0`.** The proved slice engine
  (`limitRowSliceEngine`) gives a `SliceConvergence` onto `(c.Carrier, c.metric s)`, including its
  conjugate-kernel floor `density_lower` (the `v^∞ > 0` on `ℛ` of the route); the proved
  Theorem 15.50 (`limitFromStrongSplitting`) applied to the split rows gives the limit maps.
* **(2c)** the proved `twoSplitRicciFlatFlatness`.

**The split rows.** `WeakBckwdsRowHyps.splitRow` is `limitRow` with the tolerance raised to
`max εᵢ (Tᵢ - kernelStartᵢ)⁻¹ ∈ (0, 1)`; the window only shrinks, and the strong splitting and
the almost staticity pass to the larger tolerance (`IsStrongSplittingMap.mono`,
`IsScaleNormalizedAlmostStatic.mono`). A `SliceConvergence` does not read the tolerance, so it
transfers field by field (`WeakBckwdsRowHyps.splitSlice`).

No `hBoot`, `NoncollapsedRFLimit*`, Box210 nullity, all-`φ`/all-`Δ` hypothesis, `Thm214Nash` or
`ℛ = ℛ*` input is used.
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
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace WeakBckwdsRowHyps

variable {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- The raised tolerance `max εᵢ (Tᵢ - kernelStartᵢ)⁻¹`. -/
def splitTolerance (X : ClosedUnitRicciSource.{u} E) (ε : ℝ) : ℝ :=
  max ε (X.time - X.kernelStart)⁻¹

/-- **The split rows**: `limitRow` with the tolerance raised to `max εᵢ (Tᵢ - kernelStartᵢ)⁻¹`.
Reducible, so that the row manifold and its instances are reducibly those of the source. -/
@[reducible] def splitRow (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := (h.limitRow hD i).D
  S := (h.limitRow hD i).S
  interval := (h.limitRow hD i).interval
  regular := (h.limitRow hD i).regular
  flow := (h.limitRow hD i).flow
  K := (h.limitRow hD i).K
  kernel := (h.limitRow hD i).kernel
  p := (X i).data.basepoint
  T := (X i).time
  tolerance := splitTolerance (X i) (ε i)
  tolerance_mem := ⟨lt_max_of_lt_left (h.tolerance_pos i),
    max_lt (h.static i).epsilon_lt_one (h.limitRow hD i).tolerance_mem.2⟩
  window := by
    refine (Icc_subset_Icc ?_ le_rfl).trans (h.limitRow hD i).window
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h.limitRow hD i).tolerance_mem.1 (le_max_right _ _)) (sq_nonneg 1)) _
  entropy := (h.limitRow hD i).entropy

/-- The raised tolerances tend to `0`. -/
theorem splitRow_tolerance_tendsto (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    (hD : ∀ i, 1 < D i) : Tendsto (fun i => (h.splitRow hD i).tolerance) atTop (𝓝 0) := by
  have := h.tolerance_tendsto.max (h.limitRow_tolerance_tendsto hD)
  rw [max_self] at this
  exact this

/-- **The row splitting binder, for the split rows** (`IsStrongSplittingMap.mono`). -/
theorem splitRow_split (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) :
    IsStrongSplittingMap (h.splitRow hD i).S.base.metric (h.splitRow hD i).K
      (h.splitRow hD i).T (h.splitRow hD i).tolerance 1 (h.splitRow hD i).p (y i) :=
  (h.split i).mono (h.tolerance_pos i) (le_max_left _ _)

/-- **The split rows are almost static at their tolerance**
(`IsScaleNormalizedAlmostStatic.mono` at unit scale, on the kernel slab). -/
theorem splitRow_static (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) :
    IsAlmostStatic (h.splitRow hD i).S (h.splitRow hD i).K (h.splitRow hD i).T
      (h.splitRow hD i).tolerance 1 (h.splitRow hD i).p := by
  have hs := (h.static i).mono (le_max_left _ _) (h.splitRow hD i).tolerance_mem.2
  have ha := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1 hs
  exact ⟨ha.epsilon_pos, ha.epsilon_lt_one, ha.radius_pos, (h.splitRow hD i).window,
    ha.ricci_energy, ha.scalar_upper, ha.scalar_lower⟩

/-- **The Ricci energy of the rows vanishes** on every compact interval of `(-∞, 0)`. -/
theorem ricciEnergyVanishes (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) :
    Thm1560RicciEnergyVanishes (h.limitRow hD) := by
  have H : Thm1560RicciEnergyVanishes (h.splitRow hD) :=
    thm1560RicciEnergyVanishes_of_static (h.splitRow_tolerance_tendsto hD) (h.splitRow_static hD)
  exact fun t₁ t₂ ht => H t₁ t₂ ht

/-- A `SliceConvergence` of the limit rows is one of the split rows: it does not read the
tolerance. -/
def splitSlice (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {hD : ∀ i, 1 < D i}
    {φ : ℕ → ℕ} {s : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence (h.limitRow hD) φ s g) :
    SliceConvergence (h.splitRow hD) φ s g where
  domain := L.domain
  domain_open := L.domain_open
  exhausts := L.exhausts
  chart := L.chart
  chart_smooth := L.chart_smooth
  chart_injOn := L.chart_injOn
  metric_converges := L.metric_converges
  radius_lower := L.radius_lower
  density_lower := L.density_lower

end WeakBckwdsRowHyps

/-! ## The children -/

/-- **Child (2a): `Ric = 0` on `ℛ` at negative times** (Theorem 15.60 (1)). For rows satisfying
(i)–(v), windows `D > 1` and every `𝔽`-limit of their limit rows, every chart point at an
interior chart time `s < 0` is Ricci flat. -/
theorem weakBckwdsDevLimitRicciFlat [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily (h.limitRow hD) φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit (h.limitRow hD) φ R C) (c : R.flow.RegularChart) {s : ℝ}
    (hsi : s ∈ interior c.times) (hs : s < 0) (q : c.Carrier) :
    metricRicciAt (c.metric s) q = 0 := by
  have htol := h.limitRow_tolerance_tendsto hD
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (s - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hR := thm1560RicciFlat_of_localCharts_closed (E := E) limitRowLocalChartsAlong_glue Y
    (h.limitRow hD) htol (h.ricciEnergyVanishes hD) φ R C hZ (s - 1) N hlt hS
  have hsc : s ∈ c.times := interior_subset hsi
  have hreg : c.toSpaceTime (q, ⟨s, hsc⟩) ∈ R.flow.regularPart :=
    ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hsi), ⟨(q, ⟨s, hsc⟩), rfl⟩⟩
  refine hR c s hsc q ⟨hreg, ?_, ?_⟩
  · change s - 1 < s
    linarith
  · exact hs

/-- **Child (2b): parallel orthonormal limit coordinates** (Theorem 15.50). For rows satisfying
(i)–(v), windows `D > 1`, every `𝔽`-limit of their limit rows and every nonempty regular chart,
at every chart time `s < 0` there are `n - 2` smooth functions on the chart with orthonormal
gradients and zero Hessians for `c.metric s`, and the chart has dimension `n`. -/
theorem weakBckwdsDevLimitParallelSplit [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (h2 : 2 ≤ n) {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily (h.limitRow hD) φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit (h.limitRow hD) φ R C) (c : R.flow.RegularChart) {s : ℝ}
    (hsc : s ∈ c.times) (hs : s < 0) (hne : Nonempty c.Carrier) :
    c.dim = n ∧ ∃ yinf : Fin (n - 2) → c.Carrier → ℝ,
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
      (∀ a b z, (c.metric s).inner z (gradientFun (c.metric s) (yinf a) z)
        (gradientFun (c.metric s) (yinf b) z) = if a = b then 1 else 0) ∧
      (∀ a z, hessTensorAt (c.metric s) (yinf a) z = 0) := by
  obtain ⟨hdim, ⟨L⟩⟩ := limitRowSliceEngine Y (h.limitRow hD) (h.limitRow_tolerance_tendsto hD)
    φ R C hZ c s hsc hs
  have hcd : c.dim = Module.finrank ℝ E := hdim hne
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hcd]; exact NeZero.ne _⟩
  obtain ⟨_, -, yinf, hcl, hgr, hhe, -⟩ := limitFromStrongSplitting (E := E) (k := n - 2)
    (by omega) Y (h.splitRow hD) y (h.splitRow_tolerance_tendsto hD) (h.splitRow_split hD) φ
    hZ.1 s hs c.dim c.Carrier (c.metric s) hcd (h.splitSlice L)
  exact ⟨hcd.trans hn, yinf, hcl.1, hgr, hhe⟩

/-! ## The target -/

/-- **`WeakBckwdsDevFlatLimitChartsStatement`, proved**: (2a) and (2b) with
`twoSplitRicciFlatFlatness` (2c). -/
theorem weakBckwdsDevFlatLimitCharts : WeakBckwdsDevFlatLimitChartsStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h hD φ R C hZ c s hsi hs q'
  have hsc : s ∈ c.times := interior_subset hsi
  obtain ⟨hcd, yinf, hsm, hgr, hhe⟩ :=
    weakBckwdsDevLimitParallelSplit hn h2 h hD hZ c hsc hs ⟨q'⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hcd]; omega⟩
  exact twoSplitRicciFlatFlatness c.dim c.Carrier (c.metric s) (n - 2) (by omega) yinf hsm hgr
    hhe (weakBckwdsDevLimitRicciFlat h hD hZ c hsi hs) q'

end RicciFlow.Bamler.Structure
