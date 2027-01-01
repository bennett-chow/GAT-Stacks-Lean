/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricChart

/-! # The regular-chart slice metric child over its fixed-base-time form

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGlueMetricRegularChartGen_of_fixedTime` proves the frozen
`RowSliceGlueMetricRegularChartStatementGen E n k Δ` (`RowSliceGenGlueMetricChart.lean`) over
the named child `RowSliceGlueMetricFixedTimeStatementGen E n k Δ`: the same convergence with the
row base times `tᵢ` replaced by the fixed limit time `-a` (and without the sequence `t`).

*Proved here (time translation).* The coordinate expression at base time `tᵢ` is that at base
time `-a` translated by `(tᵢ + a, 0, 0, 0)`; the limit does not depend on the time coordinate;
translations preserve iterated derivatives (`iteratedFDeriv_comp_add_right`), and `tᵢ + a → 0`
(`(X i).time = 0` and `(X i).time - tᵢ → a`), so the window `[-η, η]` translated by `tᵢ + a`
lies eventually in the window `[-2η, 2η]` of the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Time translation of `C^p` convergence -/

section Shift

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **`C^p` convergence under vanishing time translations.** If `Φ k → Φ∞` in `C^p` on
`[-η, η] × S`, the limit does not depend on the time coordinate and `d k → 0`, then the
translates `q ↦ Φ k (q + (d k, 0))` converge to `Φ∞` in `C^p` on `[-η/2, η/2] × S`. -/
theorem MapCPConvergenceOn.timeShift {η : ℝ} {S : Set V} {p : ℕ} {Φ : ℕ → ℝ × V → G}
    {Φinf : ℝ × V → G} (h : MapCPConvergenceOn (Icc (-η) η ×ˢ S) p Φ Φinf)
    (hinf : ∀ q q' : ℝ × V, q.2 = q'.2 → Φinf q = Φinf q') {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hη : 0 < η) :
    MapCPConvergenceOn (Icc (-(η / 2)) (η / 2) ×ˢ S) p
      (fun k q => Φ k (q + (d k, 0))) Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  obtain ⟨k1, hk1⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hd) (η / 2) (by positivity))
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have hdk : |d k| < η / 2 := by
    have := hk1 k (le_of_max_le_right hk)
    rwa [Real.dist_eq, sub_zero] at this
  have he : (fun y : ℝ × V => Φ k (y + (d k, 0)) - Φinf y) =
      fun y => Φ k (y + (d k, 0)) - Φinf (y + (d k, 0)) := by
    funext y
    rw [hinf y (y + (d k, 0)) (by simp)]
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => Φ k z - Φinf z) r
    ((d k, 0) : ℝ × V) x
  have hx' : x + (d k, 0) ∈ Icc (-η) η ×ˢ S := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hab := abs_lt.1 hdk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.fst_add]
      linarith
    · simpa using h3
  have h1 := hk0 k (le_of_max_le_left hk) r hr _ hx'
  simp only [mapDerivNorm] at h1 ⊢
  rw [he, h2]
  exact h1

end Shift

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child at the fixed base time `-a` -/

variable (E) in
/-- **Child (slice metric convergence in a regular chart at the fixed base time `-a`).** In the
situation of `RowSliceGlueMetricRegularChartStatementGen` (without the sequence `t`), the slices
`y ↦ ψᵢ(φ(y, -a))` of the glued maps, read at the row times `-a + σ` (`|σ| ≤ η`), pull back the
row metrics to the chart metric `g'_{φ,-a}` in every `C^p`, on compacta of `c'`.

Why it is true (Bamler II Theorem 9.31(a); Bamler III l.4552–4561): at `σ = 0` this is
`D.slice_metric` at the time `-a` (`ℛ_{-a} ⊆ ℛ*` by hypothesis; the row pole times are `0`).
For `σ ≠ 0`, `∂_σ g_i(-a + σ) = -2 Ric_{g_i(-a + σ)}`, and the higher `σ`-derivatives are
polynomial in `∇^j Rm` with a factor `∇^l Ric`. The rows are almost static with `δᵢ → 0`
(`∫∫ |Ric|² dν dt ≤ δᵢ` on `[-δᵢ⁻¹, -δᵢ]`); the conjugate kernel has a positive floor on
compacta of `ℛ*` over a time window (`density_lower`), and `|Rm|` with all its derivatives is
bounded there (`radius_lower` and Shi). So `ψᵢ^* ∇^l Ric_{g_i} → 0` uniformly on the compact
space-time region `ψᵢ(φ(c'⁻¹ K, -a)) × [-a - η, -a + η]` for small `η`, and the
`dψᵢ`-pullbacks have bounded derivatives (they converge at `σ = 0`). Integrating in `σ` gives
the convergence on the window to the `σ`-independent limit. Nothing uses `n = 4`. -/
def RowSliceGlueMetricFixedTimeStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (-a) (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c')
        (limitMetricCoord (φc.metric (-a)) c')

/-! ## The parent -/

/-- **The regular-chart slice metric child over its fixed-base-time form** (time translation). -/
theorem rowSliceGlueMetricRegularChartGen_of_fixedTime {n k Δ : ℕ}
    (h : RowSliceGlueMetricFixedTimeStatementGen.{u} E n k Δ) :
    RowSliceGlueMetricRegularChartStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  obtain ⟨η, hη, hconv'⟩ := h hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have hd : Tendsto (fun i => t (φ (κ i)) + a) atTop (𝓝 0) := by
    have h1 := hA.comp (hφ.comp hκ).tendsto_atTop
    have h2 : Tendsto (fun i => (X (φ (κ i))).time - t (φ (κ i))) atTop (𝓝 a) := h1
    have h3 := (tendsto_const_nhds (x := a)).sub h2
    simp only [htime, zero_sub, sub_neg_eq_add, sub_self] at h3
    have h4 : (fun i => t (φ (κ i)) + a) = fun i => a + t (φ (κ i)) := by
      funext i
      ring
    rw [h4]
    exact h3
  refine ⟨η / 2, by positivity, fun p => ?_⟩
  have h1 := MapCPConvergenceOn.timeShift (hconv' p)
    (fun q q' hq => by simp only [limitMetricCoord]; rw [hq]) hd hη
  convert h1 using 1
  funext i q
  have hq : q + (t (φ (κ i)) + a, 0) = (q.1 + (t (φ (κ i)) + a), q.2) :=
    Prod.ext rfl (add_zero q.2)
  rw [hq]
  simp only [rowMetricCoord]
  rw [show -a + (q.1 + (t (φ (κ i)) + a)) = t (φ (κ i)) + q.1 by ring]

end RicciFlow.Bamler.Structure
