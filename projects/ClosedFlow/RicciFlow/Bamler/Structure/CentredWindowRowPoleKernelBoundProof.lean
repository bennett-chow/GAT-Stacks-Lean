/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowRowKernelShiftProof
import RicciFlow.Bamler.Structure.CentredRowPolePointKernelBoundProof
import RicciFlow.Bamler.Structure.CentredWindowChartPStarRadiusChildren

/-! # (α2w) the window row pole-kernel bound, and the window-`a` coordinate sup bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`) and
`Lem_splitting_map_HE_control_beyond` (lines 6454–6488); Bamler II, arXiv:2008.09298v2,
Definition 6.10 and Theorem 9.31(c).

* `centredWindowRowPolePointKernelBound`: (α2a) on the window `(a, 0)`, the window-parametric
  form of `centredRowPolePointKernelBound_of_children` (slab time `a - 1` instead of `-1`; the
  slab inclusion and the times `shiftStart ≤ t(x)` of `Dg.point_tendsto` hold eventually, so the
  sequence of times is `max (t(x)) shiftStartᵢ`, eventually `t(x)`).
* `centredWindowRowPoleKernelBound_of_anyWindow`: (α2w) `CentredWindowRowPoleKernelBoundStatement`
  over the child `LimitRowMapLocalDistanceAnyWindowStatement`, assembled as
  `centredRowPoleKernelBound_of_children` with `centredWindowRowKernelLocalShift`.
* `centredWindowChartCoordSup_of_anyWindow`: the frozen `CentredWindowChartCoordSupStatement`
  over the same child (through `centredWindowChartCoordSup_of_rowBound`).

The child is used only for windows with `shiftStart_{φ (k + M)} ≥ a` for some `k`, impossible for
`a > -100.5` (`centredWindowRowMapLocalDistance`).

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay` or `Thm1550Compactness/TimeInvariant/Product`.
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

section Window

variable [NeZero (Module.finrank ℝ E)] {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

/-- **(α2a) on the window `(a, 0)`.** For `x ∈ S`, eventually the supplied-kernel `W₁` at
`zᵢ - 1/2 + a = Tᵢ + (a - 1)` between `ν_{pᵢ, zᵢ + 1/2}` and `ν_{Dg.map i x, Tᵢ + t(x)}` is
`≤ Λ₁ + 1/2`: the pole convergence `centredRowPoleConverges`, `Dg.point_tendsto`, the generic
`limitToRowKernelWasserstein_le` at the limit times `a - 1 < r`, and the row transfer
`centredRowSlab_wassersteinOnePrimal_eq` at the slab time `a - 1`. -/
theorem centredWindowRowPolePointKernelBound (h : CentredPastRows A X e y w T₀ L z p B δ D)
    (Y : ℝ) (hent : h.PoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) {a : ℝ} {M : ℕ} (ha : a < 0)
    {hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
    (S : Set R.flow.SpaceTime)
    (hSsub : S ⊆ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat)
    (r : R.times) (Λ₁ : ℝ≥0) (hr1 : a < (r : ℝ)) (hrS : ∀ x ∈ S, r < x.time)
    (hΛ₁ : ∀ o : R.flow.SpaceTime, (o.time : ℝ) = 0 → ∀ x ∈ S,
      ∀ (h₁ : r ≤ o.time) (h₂ : r ≤ x.time),
        wassersteinOnePrimal (R.flow.kernelProbability r o.time h₁ o.point)
          (R.flow.kernelProbability r x.time h₂ x.point) ≤ (Λ₁ : ℝ≥0∞))
    (x : R.flow.SpaceTime) (hx : x ∈ S) :
    ∀ᶠ i in atTop, ∀ (s t : ℝ), s = (z (φ i)).time - 1 / 2 + a →
      t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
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
  obtain ⟨xs, hxs, hxsc⟩ := centredRowPoleConverges Y (h.limitRow Y hent) φ R C hlim o rfl
  -- eventually the slab of row `φ i` reaches back to `a - 1`
  have hsh : ∀ k, (h.limitRow Y hent (φ k)).shiftStart = -(1 / 2 + (δ (φ k))⁻¹) :=
    fun k => h.limitRow_shiftStart Y hent (φ k)
  have hev₀ : ∀ᶠ k in atTop, (h.limitRow Y hent (φ k)).shiftStart ≤ a - 1 := by
    filter_upwards [h.eventually_window_inv hlim.1 ha] with k hk
    rw [hsh k]; linarith
  have hneg : ∀ k, (h.limitRow Y hent (φ k)).shiftStart < 0 := by
    intro k; rw [hsh k]; linarith [h.inv_ge (φ k)]
  -- the times `max (t(x)) shiftStartₖ`, eventually `t(x)`
  set sq : ℕ → ℝ := fun k => max (x.time : ℝ) (h.limitRow Y hent (φ k)).shiftStart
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
  have hord : (limitRowFamily (h.limitRow Y hent) φ R (none.map id)).times.OrdConnected := by
    rw [show (limitRowFamily (h.limitRow Y hent) φ R (none.map id)).times = Iic 0 from
      hlim.2.1]
    exact ordConnected_Iic
  have hev := limitToRowKernelWasserstein_le.{u, u} (C.reindex (Option.map id))
    (fun t => hlim.2.2.2.2.2.1 t) (fun t => hlim.2.2.2.2.2.2.1 t) hord R.subset o x xs xs' hxsc
    hxsc' ⟨a - 1, hsR⟩ r hro hrx (show a - 1 < (r : ℝ) by linarith) (Λ₁ : ℝ≥0∞)
    (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num))
    (hΛ₁ o rfl x hx hro.le hrx.le)
  filter_upwards [hev, hev₀, hsqev] with i hi hshi hsqi
  intro s t hs ht has h₁ h₂ h₃ h₄
  have hτm : a - 1 ∈ (h.limitRow Y hent (φ i)).slabPair.times :=
    ⟨hshi, by linarith⟩
  have hx0 : ((xs i).time : ℝ) = 0 := (hxs i).1
  have hxt : ((xs' i).time : ℝ) = x.time := (hxs' i).1.trans hsqi
  have hτ₁ : a - 1 < (xs i).time := by rw [hx0]; linarith
  have hτ₂ : a - 1 < (xs' i).time := by rw [hxt]; linarith [hxw.1]
  have hb := hi ⟨a - 1, hτm⟩ le_rfl hτ₁.le hτ₂.le
  have heq := CentredPastRows.centredRowSlab_wassersteinOnePrimal_eq h Y hent (φ i)
    ⟨a - 1, hτm⟩ (xs i) (xs' i) hτ₁ hτ₂ hτ₁.le hτ₂.le (p (φ i)) (Dg.map i x) (hxs i).2
    (hxs' i).2 s ((z (φ i)).time + 1 / 2) t
    (by rw [hs]; change _ = (z (φ i)).time + 1 / 2 + (a - 1); ring)
    (by rw [hx0, add_zero]) (by rw [ht, hxt]) has h₁ h₂ h₃ h₄
  rw [← heq]
  have hfin : ((Λ₁ : ℝ≥0∞) + ENNReal.ofReal (1 / 2)).toReal = (Λ₁ : ℝ) + 1 / 2 := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [← hfin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hb

end Window

/-- **(α2w) `CentredWindowRowPoleKernelBoundStatement`, over the map-distance child.** As
`centredRowPoleKernelBound_of_children`: for `x ∈ S` take `U` from
`centredWindowRowKernelLocalShift`; on `U ∩ S` the triangle inequality at `zᵢ - 1/2 + a`
through `ν_{Dg.map i x}` gives `(Λ₁ + 1/2) + 1/2`; `IsCompact.induction_on` covers `S`. -/
theorem centredWindowRowPoleKernelBound_of_anyWindow
    (hany : LimitRowMapLocalDistanceAnyWindowStatement.{u} E) :
    CentredWindowRowPoleKernelBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha hSet hI hIn hcompat Dg S
    hSc hSsub r Λ₁ hr1 hrS hΛ₁
  refine hSc.induction_on (p := fun U : Set R.flow.SpaceTime =>
    ∀ᶠ i in atTop, ∀ x ∈ U, ∀ (s t : ℝ),
      s = (z (φ i)).time - 1 / 2 + a → t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ (z (φ i)).time + 1 / 2)
        (h₂ : (z (φ i)).time + 1 / 2 ≤ (X (φ i)).time) (h₃ : s ≤ t) (h₄ : t ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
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
    obtain ⟨U, hU, hev⟩ := centredWindowRowKernelLocalShift h Y hent hlim ha Dg
      (fun x' hx' ε hε => centredWindowRowMapLocalDistance hany h Y hent hlim hSet Dg hx' hε)
      S hSc hSsub x hx
    refine ⟨S ∩ U, inter_mem_nhdsWithin S hU, ?_⟩
    have hpt := centredWindowRowPolePointKernelBound h Y hent hlim ha Dg S hSsub r Λ₁ hr1 hrS
      hΛ₁ x hx
    filter_upwards [hpt, hev] with i hi hiU x' hx' s t hs ht has h₁ h₂ h₃ h₄
    obtain ⟨hsw, -⟩ := hSsub hx
    have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
    have hm₁ : s ≤ (h.limitRow Y hent (φ i)).T + (x.time : ℝ) := by
      rw [hT, hs]; linarith [hsw.1]
    have hm₂ : (h.limitRow Y hent (φ i)).T + (x.time : ℝ) ≤ (X (φ i)).time := by
      rw [hT]; linarith [hsw.2, h.time (φ i)]
    refine (riemannianWassersteinOne_toReal_triangle _ _
      (conjugateKernelProbability (X (φ i)).data.S.base.metric (X (φ i)).kernel
        (X (φ i)).isKernel has hm₁ hm₂ (Dg.map i x)) _).trans ?_
    have e1 := hi s _ hs rfl has h₁ h₂ hm₁ hm₂
    have e2 := hiU x' ⟨hx'.2, hx'.1⟩ s _ t hs rfl ht has hm₁ hm₂ h₃ h₄
    linarith

/-- **`CentredWindowChartCoordSupStatement`, over the map-distance child only.** -/
theorem centredWindowChartCoordSup_of_anyWindow
    (hany : LimitRowMapLocalDistanceAnyWindowStatement.{u} E) :
    CentredWindowChartCoordSupStatement.{u} E :=
  centredWindowChartCoordSup_of_rowBound (centredWindowRowPoleKernelBound_of_anyWindow hany)

end RicciFlow.Bamler.Structure
