/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowKernelLocalShiftProof
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof

/-! # (α2b) on the window `(a, 0)`: the local shift of row kernels

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31(c); Bamler I, arXiv:2008.07093, Proposition 3.13.

`centredWindowRowKernelLocalShift` is the window-parametric form of the proved window-`-1` lemma
`centredRowKernelLocalShift_of_mapDistance`: base time `zᵢ - 1/2 + a` instead of `zᵢ - 1/2`,
the slab inclusion `zᵢ - δᵢ⁻¹ ≤ zᵢ - 1/2 + a` holding eventually. It takes the map-distance
bound of the window as a hypothesis, supplied by `centredWindowRowMapLocalDistance`:

* if every row of the tail has `shiftStart < a` (always the case for `a > -100.5`), by the
  proved generic `limitRowMapLocalDistance`;
* otherwise by the one open child frozen here, `LimitRowMapLocalDistanceAnyWindowStatement`:
  `limitRowMapLocalDistance` without its hypothesis `∀ k, shiftStart < a`, which holds for all
  but finitely many rows anyway (`LimitRow.shiftStart_tendsto_atBot`).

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

variable (E) in
/-- **Child, open: `limitRowMapLocalDistance` for every window.** Bamler II, Theorem 9.31(b),
(c). For glued maps `D` of the window `(a, 0)` along the whole sequence, `x ∈ ℛ*` and `ε > 0`,
there is a neighbourhood `U` of `x` such that eventually, for all `x' ∈ U` and both
`τ ∈ {t(x), t(x')}`, `d_{g_k(T_k + τ)}(D.map k x, D.map k x') ≤ ε`.

*Why true.* This is the proved `limitRowMapLocalDistance` without its hypothesis
`∀ k, (Z (φ (k + M))).shiftStart < a`. That hypothesis holds for all `k ≥ N` (tolerances `→ 0`,
so `shiftStart → -∞`, `LimitRow.shiftStart_tendsto_atBot`), and every conclusion is eventual in
`k`; the proof (chart box, `joint_metric` at order `0`, the worldline field of `time_vector`) only
reads rows of the tail. Implementational, not mathematical: the generic lemmas it calls
(`limitRowAlongWholeTestsDensityEq`, `limitRowGlueWorldlineChartField`) carry the global form.
*Estimate.* About 150 lines: an eventual form of those two lemmas' uses of `hlt`, or a tail
shift of the window. -/
def LimitRowMapLocalDistanceAnyWindowStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
      (x : R.flow.SpaceTime), x ∈ limitRowStar Z φ R C M a hI hIn hcompat →
    ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
      riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + τ))
        (D.map k x) (D.map k x') ≤ ENNReal.ofReal ε

section Window

variable [NeZero (Module.finrank ℝ E)] {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

omit [NeZero (Module.finrank ℝ E)] in
/-- Eventually `δ_{φ i}⁻¹ ≥ 1/2 - a`: the window base time `zᵢ - 1/2 + a` is in the slab. -/
theorem CentredPastRows.eventually_window_inv (h : CentredPastRows A X e y w T₀ L z p B δ D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ i in atTop, 1 / 2 - a ≤ (δ (φ i))⁻¹ := by
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := h.tendsto.comp hφ.tendsto_atTop
  have hc : 0 < (1 / 2 - a)⁻¹ := inv_pos.2 (by linarith)
  filter_upwards [(tendsto_order.1 hδφ).2 _ hc] with i hd
  have := (inv_lt_inv₀ hc (h.pos (φ i))).2 hd
  rw [inv_inv] at this
  exact this.le

/-- **The map-distance bound on the window `(a, 0)`** for the centred limit rows: by the proved
`limitRowMapLocalDistance` when every tail row has `shiftStart < a`, else by the child. -/
theorem centredWindowRowMapLocalDistance
    (hany : LimitRowMapLocalDistanceAnyWindowStatement.{u} E)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) {a : ℝ} {M : ℕ}
    (hSet : Setting (limitRowWindow (h.limitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
      riemannianEDistOf ((X (φ i)).data.S.base.metric ((h.limitRow Y hent (φ i)).T + τ))
        (Dg.map i x) (Dg.map i x') ≤ ENNReal.ofReal ε := by
  by_cases hlt : ∀ k, (h.limitRow Y hent (φ (k + M))).shiftStart < a
  · exact limitRowMapLocalDistance (h.limitRow_tolerance_tendsto Y hent) hlim hlt hSet
      Dg.toLimitRowSpacetimeMapsAlong' hx hε
  · exact hany (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim a M hSet hI
      hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' x hx ε hε

/-- **(α2b) on the window `(a, 0)`.** Every `x ∈ S` has a neighbourhood `U` such that
eventually, for all `x' ∈ U ∩ S`,
`d_{W₁}^{zᵢ - 1/2 + a}(ν_{Dg.map i x, Tᵢ + t(x)}, ν_{Dg.map i x', Tᵢ + t(x')}) ≤ 1/2`. The
window-parametric form of `centredRowKernelLocalShift_of_mapDistance` (the case `a = -1`, where
the slab inclusion holds for every row): map distance `≤ 1/4` (`hd`), the drift bound
`LimitRow.exists_wassersteinOne_drift_le` under the radius floor `Dg.radius_lower`, and
`rowTwoPoint_wasserstein_le_ls`. -/
theorem centredWindowRowKernelLocalShift (h : CentredPastRows A X e y w T₀ L z p B δ D)
    (Y : ℝ) (hent : h.PoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) {a : ℝ} {M : ℕ} (ha : a < 0)
    {hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
    (hd : ∀ x ∈ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
        riemannianEDistOf ((X (φ i)).data.S.base.metric ((h.limitRow Y hent (φ i)).T + τ))
          (Dg.map i x) (Dg.map i x') ≤ ENNReal.ofReal ε)
    (S : Set R.flow.SpaceTime) (hSc : IsCompact S)
    (hSsub : S ⊆ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat)
    (x : R.flow.SpaceTime) (hx : x ∈ S) :
    ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ x' ∈ U ∩ S, ∀ (s t t' : ℝ),
      s = (z (φ i)).time - 1 / 2 + a → t = (h.limitRow Y hent (φ i)).T + (x.time : ℝ) →
      t' = (h.limitRow Y hent (φ i)).T + (x'.time : ℝ) →
      ∀ (has : (X (φ i)).kernelStart ≤ s) (h₁ : s ≤ t) (h₂ : t ≤ (X (φ i)).time)
        (h₃ : s ≤ t') (h₄ : t' ≤ (X (φ i)).time),
      (riemannianWassersteinOne ((X (φ i)).data.S.base.metric s)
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
  filter_upwards [hrad, hev, h.eventually_window_inv hlim.1 ha] with i hi hdi hinv x' hx' s t t'
    hs ht ht' has h₁ h₂ h₃ h₄
  obtain ⟨hsw, -⟩ := hSsub hx
  obtain ⟨hsw', -⟩ := hSsub hx'.2
  have hT : (h.limitRow Y hent (φ i)).T = (z (φ i)).time + 1 / 2 := rfl
  have hss : splittingStart (z (φ i)).time (δ (φ i)) 1 ≤ s := by
    rw [hs]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hgap : |(x'.time : ℝ) - x.time| < ρ ^ 2 := hx'.1.1
  rw [abs_lt] at hgap
  -- the drift bound at a point of `S`, at its own time
  have hdr : ∀ (x₀ : R.flow.SpaceTime), x₀ ∈ S → ∀ (u u' : ℝ),
      u' = (h.limitRow Y hent (φ i)).T + (x₀.time : ℝ) → s < u → u ≤ u' → u' - u ≤ ρ ^ 2 →
      ∀ (hu₁ : splittingStart (h.limitRow Y hent (φ i)).T (h.limitRow Y hent (φ i)).tolerance 1
          ≤ u) (hu₂ : u ≤ u') (hu₃ : u' ≤ (h.limitRow Y hent (φ i)).T),
      (riemannianWassersteinOne ((h.limitRow Y hent (φ i)).S.base.metric u)
        (conjugateKernelProbability (h.limitRow Y hent (φ i)).S.base.metric
          (h.limitRow Y hent (φ i)).K (h.limitRow Y hent (φ i)).heatKernel hu₁ hu₂ hu₃
          (Dg.map i x₀))
        (Measure.dirac (Dg.map i x₀)).toProbabilityMeasure).toReal ≤ K₀ * ρ := by
    intro x₀ hx₀ u u' hu' hsu huu' hgu hu₁ hu₂ hu₃
    obtain ⟨hsw₀, -⟩ := hSsub hx₀
    have hst : splittingStart (h.limitRow Y hent (φ i)).T (h.limitRow Y hent (φ i)).tolerance 1
        < u := by
      rw [h.limitRow_splittingStart_eq_ls Y hent (φ i)]; linarith
    have hu'T : u' < (h.limitRow Y hent (φ i)).T := by rw [hu']; linarith [hsw₀.2]
    have hr : ENNReal.ofReal ρ < curvatureRadius (h.limitRow Y hent (φ i)).S (Dg.map i x₀) u' := by
      rw [hu']
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hρr).trans_le (hi x₀ hx₀)
    have := hdrift (h.limitRow Y hent (φ i)) (Dg.map i x₀) hρpos hu₁ hu₂ hu₃ hst hu'T hgu hr
    calc _ ≤ C₁ * ρ + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * ρ) := this
      _ = K₀ * ρ := by rw [hK₀]; ring
  have hcomm : ∀ (τ : ℝ) (a b : (X (φ i)).data.M),
      riemannianEDistOf ((X (φ i)).data.S.base.metric τ) a b =
        riemannianEDistOf ((X (φ i)).data.S.base.metric τ) b a := by
    intro τ a b
    rw [← riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_dirac]
  rcases le_total t t' with htt' | ht't
  · have ht'T : t' ≤ (h.limitRow Y hent (φ i)).T := by rw [ht', hT]; linarith [hsw'.2]
    have key := h.rowTwoPoint_wasserstein_le_ls Y hent (φ i) (Dg.map i x) (Dg.map i x') hss
      htt' ht'T has h₁ h₂ h₃ h₄
    have hd1 := hdi x' hx'.1.2 x.time (Or.inl rfl)
    rw [← ht] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : s < t := by rw [hs, ht]; linarith [hsw.1]
    have hdd := hdr x' hx'.2 t t' ht' hst htt' (by rw [ht, ht']; linarith)
      ((h.limitRow_splittingStart_eq_ls Y hent (φ i)).trans_le (hss.trans h₁)) htt' ht'T
    linarith
  · have htT : t ≤ (h.limitRow Y hent (φ i)).T := by rw [ht, hT]; linarith [hsw.2]
    rw [riemannianWassersteinOne_comm]
    have key := h.rowTwoPoint_wasserstein_le_ls Y hent (φ i) (Dg.map i x') (Dg.map i x) hss
      ht't htT has h₃ h₄ h₁ h₂
    have hd1 := hdi x' hx'.1.2 x'.time (Or.inr rfl)
    rw [← ht', hcomm] at hd1
    have hd1' := ENNReal.toReal_le_of_le_ofReal (by norm_num) hd1
    have hst : s < t' := by rw [hs, ht']; linarith [hsw'.1]
    have hdd := hdr x hx t' t ht hst ht't (by rw [ht, ht']; linarith)
      ((h.limitRow_splittingStart_eq_ls Y hent (φ i)).trans_le (hss.trans h₃)) ht't htT
    linarith

end Window

end RicciFlow.Bamler.Structure
