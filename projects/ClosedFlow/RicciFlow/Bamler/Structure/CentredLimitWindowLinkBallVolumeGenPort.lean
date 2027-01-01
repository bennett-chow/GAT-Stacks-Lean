/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupGenPort
import RicciFlow.Bamler.Structure.OriginalTransportEntropy
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # (κ1b-2-i-a-Gen) the volume floor at the link points, ported; `linkPort` closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Job J370.

* `centredLimitWindowLinkBallVolumeGen` proves the open port child
  `CentredLimitWindowLinkBallVolumeStatementGen` (`CentredLimitWindowLinkRateDecayGenSplit.lean`),
  the port of the proved `n = 4` `centredLimitWindowLinkBallVolume`
  (`CentredLimitWindowLinkBallVolumeProof.lean`).
* `centredLimitWindowLinkEarlyDriftOfStepCaptureGen` closes the leaf `linkPort` (κ1b-2-P-Gen)
  `CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen` with no hypotheses, through
  `centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_ballVolume` (J360).

## The port

The first half (link segment, glued maps `Dg`, the `P*` radius of the compact link segment, the
reach, the static floor, the forward static distortion, `d(xₖ, Qₖ) ≤ ρ/4`) is copied from J352's
`centredLimitWindowLinkCoordSupGen'` (`CentredLimitWindowLinkCoordSupGenPort.lean`). Its `P*`
radius `centredWindowChartPStarRadiusGen_of_rowBound centredWindowRowPoleKernelBoundGen` at
window `a = -1` gives membership in `P*(pₖ, sₖ; Λ, W, 1/2)` with base window `W = 3/2`, not the
`n = 4` `P*(…; Λ, 1/2, 1/2)`. So:

* (BV-0) `lbvg_row_mem`: the overlap containment (kernel on `[sₖ - 3/2, sₖ + 1]`, as in J352's
  `wcsg_row_bound`) puts `(xₖ, Tₖ + τ)` into `P*(pₖ, sₖ; 2 A₀ + Λ, W, 1/2)`;
* (BV-1) `lbvg_row_volume`: the row volume lemma `lbv_row_volume` re-run at base time
  `sₖ - W = sₖ - 3/2`. The entropy transport `pointedNashEntropy_ge_of_transport_and_waiting_time`
  now has waiting time `1/4`, `L = 6` (`W ≤ 6 · 1/4`) and `W₁ ≤ 2Λ √(1/4)`; the constants stay
  dimension-free apart from `finrank E`.

Dictionary: `h.limitRow ↦ h.pastLimitRow`, `(z k).time ↦ s k`, `h.start_add ↦ h.pastStartAdd`,
`h.{kernelStart, time, entropy} ↦ h.{kernel_start, pole_after, entropy_lower}`, `4 ↦ n`. The
private helpers `lbv_slab`, `lbv_pstar_transfer` are copied as `lbvg_slab`, `lbvg_pstar_transfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Bamler.Volume
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The volume floor constant `c(n) e^{-B} (ρ/(8n))ⁿ` of one row, base window `3/2`
(transport budget with `L = 6`). -/
private def lbvgConst (n : ℕ) (A : ℝ) (Λ : ℝ≥0) (ρ : ℝ) : ℝ :=
  noncollapseVolumeConstant n * Real.exp (-waitingTransportNashBudget n A (2 * Λ) 6) *
    (ρ / (8 * n)) ^ n

private theorem lbvgConst_pos {n : ℕ} (hn : 0 < n) (A : ℝ) (Λ : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < lbvgConst n A Λ ρ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lbvgConst
  have := noncollapseVolumeConstant_pos n
  positivity

/-- **(BV-1) One row, base window `W = 3/2`.** A pole `(p, z)` with `𝒩_{p,z}(z - s₀) ≥ -A` on a
regular slab `[s₀, z + 1]`, `s₀ + 100 ≤ z`, a point `(x, t)`, `t ∈ [z - 1/2, z]`, in
`P*(p, z; Λ, W, 1/2)` with `r_Rm(x, t) ≥ ρ`: then `|B_t(x, ρ/8)| ≥ lbvgConst n A Λ ρ`. The port
of `lbv_row_volume` with the entropy transport at base time `z - W`. -/
private theorem lbvg_row_volume [NeZero (Module.finrank ℝ E)] (X : ClosedUnitRicciSource.{u} E)
    {s₀ z t ρ A : ℝ} {p x : X.data.M} {Λ W : ℝ≥0} (eW : (W : ℝ) = 3 / 2)
    (hka : X.kernelStart ≤ s₀) (h100 : s₀ + 100 ≤ z) (hb : z + 1 ≤ X.time)
    (hreg : Icc s₀ (z + 1) ⊆ X.domain.regular)
    (hN : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s₀ z p)
    (ht : t ∈ Icc (z - 1 / 2) z) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrad : ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x t)
    (hmem : (x, t) ∈ kernelParabolicNeighborhood X.isKernel (p, z) Λ W (1 / 2)) :
    ENNReal.ofReal (lbvgConst (Module.finrank ℝ E) A Λ ρ) ≤
      sliceVolume X.data.S.base.metric t (riemannianBallOf (X.data.S.base.metric t) x (ρ / 8)) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  set q : ℝ := ρ / (8 * Module.finrank ℝ E) with hqdef
  have hq : 0 < q := by positivity
  have hnq : (Module.finrank ℝ E : ℝ) * q = ρ / 8 := by
    rw [hqdef]; field_simp
  have hq8 : q ≤ ρ / 8 := by rw [← hnq]; nlinarith
  have hq2 : q ^ 2 ≤ 1 / 4 := by
    have h1 : q ≤ 1 / 8 := by linarith
    nlinarith
  have hKr : IsEvolvingHeatKernel X.data.S.base.metric s₀ (z + 1) X.kernel :=
    X.isKernel_restrict hka (by linarith) hb hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric s₀ (z + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo s₀ (z + 1) ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcar : Icc s₀ (z + 1) ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  obtain ⟨_, _, _, _, _, hW⟩ : (x, t) ∈ kernelParabolicNeighborhood hKr (p, z) Λ W (1 / 2) :=
    by
      obtain ⟨_, _, h3, _, h5, h6⟩ := hmem
      exact ⟨by dsimp only; rw [eW]; linarith, by dsimp only; linarith, h3,
        by dsimp only; linarith [ht.2], h5, h6⟩
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hD : ((2 * Λ : ℝ≥0) : ℝ) * Real.sqrt (1 / 4) = Λ := by
    rw [hsq]; push_cast; ring
  have htarget := pointedNashEntropy_ge_of_transport_and_waiting_time (2 * Λ) 6 X.data.S
    X.data.isSolution hKr hg hflow hcar (r := z - (W : ℝ)) (T := z)
    (τ₀ := z - s₀) (δ := 1 / 4) (t := t) (ρ := q) (Y := A) (by norm_num)
    (by rw [eW]; linarith) (by rw [eW]; linarith) (by linarith) (by linarith)
    (by linarith) ⟨by rw [eW]; linarith [ht.1], ht.2⟩ (by rw [eW]; norm_num) hq
    hq2 hn p x (hW.le.trans hD.symm.le) (by rwa [sub_sub_cancel])
  -- the scalar curvature bound on `B(x, q)`
  have htc : t ∈ X.domain.carrier := hcar ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcr := isCurvatureRadius_of_lt X.data.S (mul_pos hnR hq)
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by rw [hnq]; linarith)) hrad)
  have hscalar (w : X.data.M) (hw : w ∈ riemannianBallOf (X.data.S.base.metric t) x q) :
      metricScalarAt (X.data.S.family.metric t) w ≤ q⁻¹ ^ 2 := by
    have hwR : w ∈ riemannianBallOf (X.data.S.base.metric t) x
        ((Module.finrank ℝ E : ℝ) * q) :=
      hw.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hcurv : curvDerivNorm 0 (X.data.S.base.metric t) w ≤
        ((Module.finrank ℝ E : ℝ) * q)⁻¹ ^ 2 := by
      change Real.sqrt (normSq0S (X.data.S.base.metric t) w 4 (X.data.S.base.rm04 t w)) ≤ _
      have htime : |t - t| ≤ ((Module.finrank ℝ E : ℝ) * q) ^ 2 := by
        simpa only [sub_self, abs_zero] using sq_nonneg ((Module.finrank ℝ E : ℝ) * q)
      exact hcr.2 t htc htime w hwR
    calc
      _ ≤ |metricScalarAt (X.data.S.base.metric t) w| := le_abs_self _
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
            curvDerivNorm 0 (X.data.S.base.metric t) w :=
        RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm _ _
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (((Module.finrank ℝ E : ℝ) * q)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hcurv (sq_nonneg _)
      _ = q⁻¹ ^ 2 := by field_simp
  have hv := volume_ball_ge_entropy_of_scalar_le X.data.S X.data.isSolution hKr hg hflow hcar hq
    (by linarith [ht.1]) (by linarith [ht.2]) hn x hscalar
  let μ := sliceVolume X.data.S.base.metric t
  have : IsFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hle : lbvgConst (Module.finrank ℝ E) A Λ ρ ≤
      μ.real (riemannianBallOf (X.data.S.base.metric t) x q) := by
    refine le_trans ?_ hv
    unfold lbvgConst
    rw [← hqdef]
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    gcongr
    exact htarget
  have hsmall : ENNReal.ofReal (lbvgConst (Module.finrank ℝ E) A Λ ρ) ≤
      μ (riemannianBallOf (X.data.S.base.metric t) x q) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr hle
  exact hsmall.trans (measure_mono fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hq8))

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem lbvg_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- `P*` membership does not see the kernel's slab beyond its own time clauses. -/
private theorem lbvg_pstar_transfer (X : ClosedUnitRicciSource.{u} E) {a b c d : ℝ}
    (hK₁ : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hK₂ : IsEvolvingHeatKernel X.data.S.base.metric c d X.kernel)
    {x₀ w : X.data.M × ℝ} {A Tm Tp : ℝ≥0}
    (hw : w ∈ kernelParabolicNeighborhood hK₁ x₀ A Tm Tp) (hc : c ≤ x₀.2 - Tm)
    (hd : x₀.2 ≤ d) (hwd : w.2 ≤ d) :
    w ∈ kernelParabolicNeighborhood hK₂ x₀ A Tm Tp := by
  obtain ⟨_, _, h3, _, h5, h6⟩ := hw
  exact ⟨hc, hd, h3, hwd, h5, h6⟩

/-- **(BV-0) The row `P*` step, base window `W = 3/2`.** On one row with pole `(p, s₀)` and
splitting start `s₁`: if `r_Rm(xₙ, T') ≥ ρ` at `T' = s₀ + 1/2 + τ`, `τ ∈ [-5/8, -1/2]`, and the
point `Q` with `d_{T'}(xₙ, Q) ≤ ρ/4` lies in `P*(p, s₀; Λ, W, 1/2)`, then `(xₙ, T')` lies in
`P*(p, s₀; 2 A₀ + Λ, W, 1/2)`: the scale-`ρ` transport puts `Q` and `(xₙ, T')` into
`P*(xₙ, T'; A₀, ρ²/8, ρ²/8)`, and the overlap containment (kernel on `[s₀ - 3/2, s₀ + 1]`)
concludes (as in J352's `wcsg_row_bound`). -/
private theorem lbvg_row_mem (A₀ : ℝ≥0)
    (hA₀ : ∀ (X : ClosedUnitRicciSource.{u} E) (T ρ t : ℝ) (x x' : X.data.M),
      X.kernelStart ≤ T - 1 → T + 1 ≤ X.time → Icc (T - 1) (T + 1) ⊆ X.domain.regular →
      0 < ρ → ρ ≤ 1 → ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x T →
      riemannianEDistOf (X.data.S.base.metric T) x x' ≤ ENNReal.ofReal (ρ / 4) →
      t ∈ Icc (T - ρ ^ 2 / 8) T →
      (x', t) ∈ kernelParabolicNeighborhood X.isKernel (x, T) A₀ (Real.toNNReal (ρ ^ 2 / 8))
        (Real.toNNReal (ρ ^ 2 / 8)))
    (X : ClosedUnitRicciSource.{u} E) {s₀ s₁ : ℝ} {p : X.data.M} {Λ W : ℝ≥0}
    (eW : (W : ℝ) = 3 / 2)
    (hreg : Icc s₁ (s₀ + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ s₁) (hst' : s₁ + 100 ≤ s₀) (htm : s₀ + 100 ≤ X.time)
    {τ ρ : ℝ} {xn Q : X.data.M} (hτ : τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1)
    (hfloor : ENNReal.ofReal ρ ≤ curvatureRadius X.data.S xn (s₀ + 1 / 2 + τ))
    (hxQ : riemannianEDistOf (X.data.S.base.metric (s₀ + 1 / 2 + τ)) xn Q ≤
      ENNReal.ofReal (ρ / 4))
    (hQ2 : (Q, s₀ + 1 / 2 + τ) ∈ kernelParabolicNeighborhood X.isKernel (p, s₀) Λ W (1 / 2)) :
    (xn, s₀ + 1 / 2 + τ) ∈
      kernelParabolicNeighborhood X.isKernel (p, s₀) (2 * A₀ + Λ) W (1 / 2) := by
  have hreg' : Icc (s₀ + 1 / 2 + τ - 1) (s₀ + 1 / 2 + τ + 1) ⊆ X.domain.regular :=
    fun r hr => hreg ⟨by linarith [hr.1, hτ.1], by linarith [hr.2, hτ.2]⟩
  have ha' : X.kernelStart ≤ s₀ + 1 / 2 + τ - 1 := by linarith [hτ.1]
  have hb' : s₀ + 1 / 2 + τ + 1 ≤ X.time := by linarith [hτ.2]
  have hQ1 := hA₀ X (s₀ + 1 / 2 + τ) ρ (s₀ + 1 / 2 + τ) xn Q ha' hb' hreg' hρ0 hρ1 hfloor hxQ
    ⟨by nlinarith, le_rfl⟩
  have hx1 := hA₀ X (s₀ + 1 / 2 + τ) ρ (s₀ + 1 / 2 + τ) xn xn ha' hb' hreg' hρ0 hρ1 hfloor
    (by rw [riemannianEDistOf_self]; exact zero_le) ⟨by nlinarith, le_rfl⟩
  -- the kernel on the regular slab `[s₀ - 3/2, s₀ + 1]`
  have hgW : MetricFamilyLocallySmoothOn X.data.S.base.metric (s₀ - 5 / 2) (s₀ + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hK' : IsEvolvingHeatKernel X.data.S.base.metric (s₀ - 3 / 2) (s₀ + 1) X.kernel :=
    X.isKernel.restrict_of_collar hgW (by linarith) (by linarith) (by linarith) (by linarith)
  have hregW : Icc (s₀ - 3 / 2) (s₀ + 1) ⊆ X.domain.regular :=
    fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg' : MetricFamilyLocallySmoothOn X.data.S.base.metric (s₀ - 3 / 2) (s₀ + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregW
  have hSR : ∀ r ∈ Ioo (s₀ - 3 / 2) (s₀ + 1), ∀ (q₁ : X.data.M) (v : TangentSpace 𝓘(ℝ, E) q₁),
      -2 * ricciTensor (X.data.S.base.metric r) q₁ v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner q₁ v v) r := by
    intro r hr q₁ v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hregW (Ioo_subset_Icc_self hr)⟩ q₁ v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hτc : ((Real.toNNReal (ρ ^ 2 / 8) : ℝ≥0) : ℝ) = ρ ^ 2 / 8 :=
    Real.coe_toNNReal _ (by positivity)
  have h12c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hsub := kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds hK' hg' hSR
    (xn, s₀ + 1 / 2 + τ) (p, s₀) A₀ Λ (Real.toNNReal (ρ ^ 2 / 8)) W
    (Real.toNNReal (ρ ^ 2 / 8)) (1 / 2) (2 * A₀ + Λ) W (1 / 2) le_rfl le_rfl
    (by dsimp only; rw [eW, hτc]; linarith [hτ.1, hρ2])
    (by dsimp only; rw [h12c, hτc]; linarith [hτ.2, hρ2])
    (by dsimp only; rw [eW])
    ⟨(Q, s₀ + 1 / 2 + τ),
      lbvg_pstar_transfer X X.isKernel hK' hQ1
        (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
        (by dsimp only; linarith [hτ.2, hρ2]),
      lbvg_pstar_transfer X X.isKernel hK' hQ2
        (by dsimp only; rw [eW]) (by dsimp only; linarith)
        (by dsimp only; linarith [hτ.2, hρ2])⟩
  exact lbvg_pstar_transfer X hK' X.isKernel
    (hsub (lbvg_pstar_transfer X X.isKernel hK' hx1
      (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
      (by dsimp only; linarith [hτ.2])))
    (by dsimp only; rw [eW]; linarith) (by dsimp only; linarith)
    (by dsimp only; linarith [hτ.2])

/-- **(κ1b-2-i-a-Gen), proved** (port of `centredLimitWindowLinkBallVolume`; see the module
docstring). -/
theorem centredLimitWindowLinkBallVolumeGen (n : ℕ) :
    CentredLimitWindowLinkBallVolumeStatementGen.{u} E n := by
  intro _ _ hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl εw hεw _ ρ hρ0
    hρ1 hρev
  obtain ⟨A₀, hA₀⟩ := closedUnitRicciSourcePStarScaleTransport (E := E)
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI'
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hRt : R.times ∈ 𝓝 t := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [ht.2])
    have hot : t ∈ c'.openTimes := by
      rcases eq_or_lt_of_le ht.1 with e1 | e1
      · exact e1 ▸ ho58
      rcases eq_or_lt_of_le ht.2 with e2 | e2
      · exact e2 ▸ ho12
      exact ⟨hIcc ht, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Icc_mem_nhds e1 e2) hIcc)⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-1, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hseg : ∀ (τ : ℝ) (hτ : τ ∈ c'.times), τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨τ, hτ⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun τ hτ hτI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨τ, hτ⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hτI))))
        (show τ ∈ Ioo (-1) 0 from ⟨by linarith [hτI.1], by linarith [hτI.2]⟩)
  -- the compact link segment and its `P*` radius (window `a = -1`, base window `3/2`)
  set Tt : Set c'.times := Subtype.val ⁻¹' Icc (-5 / 8 : ℝ) (-1 / 2) with hTt
  have hTc : IsCompact Tt := by
    rw [Subtype.isCompact_iff, hTt, Subtype.image_preimage_coe, inter_eq_right.2 hIcc]
    exact isCompact_Icc
  set Sg : Set R.flow.SpaceTime := c'.toSpaceTime '' ({b} ×ˢ Tt) with hSg
  have hSc : IsCompact Sg :=
    (isCompact_singleton.prod hTc).image c'.isOpenEmbedding_toSpaceTime.continuous
  have hSseg : Sg ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨⟨b', τ⟩, ⟨hb', hτ⟩, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact hseg τ τ.2 hτ
  obtain ⟨Λ, hΛ⟩ := centredWindowChartPStarRadiusGen_of_rowBound
    centredWindowRowPoleKernelBoundGen hdim hn2 h Y hent hlim (by norm_num) hS Dg Sg hSc hSseg
  set W : ℝ≥0 := Real.toNNReal (1 / 2 - -1) with hW
  have eW : (W : ℝ) = 3 / 2 := by
    rw [hW, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun k => Lc.chart (σ k) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hseg (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = Dg.map k (c'(b, -1/2))`
  obtain ⟨ρP, hρP, hflP⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hseg
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  have hLf1 : 1 ≤ Lf := Real.one_le_exp (by positivity)
  set R₀ : ℝ := ρP / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ / 8 with hε
  have hε0 : 0 < ε := by positivity
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have he₀ε : e₀ ≤ ε := (min_le_right _ _).trans (div_le_self hε0.le hLf1)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num) hint' hseg (e₀ / 2) (half_pos he₀0)
  have hσt := hσ.tendsto_atTop
  -- the constant with `Λ' = 2 A₀ + Λ`
  refine ⟨lbvgConst (Module.finrank ℝ E) A (2 * A₀ + Λ) ρ,
    lbvgConst_pos (Nat.pos_of_ne_zero (NeZero.ne _)) A (2 * A₀ + Λ) hρ0, ?_⟩
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hflP,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0), hσt.eventually hΛ, hρev]
    with k hkN hkfl hkst hkx hkΛ hkρ τ hτ0
  have hτ : τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨hτ0.1, by linarith [hτ0.2, hεw]⟩
  set Xr := h.pastLimitRow Y hent (φ (σ k)) with hXr
  have hXa : Xr.shiftStart < -1 := by
    have hh := hlt (σ k - N)
    rwa [Nat.sub_add_cancel hkN] at hh
  set P := Dg.map (σ k) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ k) x with hxn
  set Q := Dg.map (σ k) (c'.toSpaceTime (b, ⟨τ, hIcc hτ⟩)) with hQ
  -- closeness at `-5/8`
  have hc58 := hkst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
      (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hkx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + τ`
  obtain ⟨hslab, hregs⟩ := lbvg_slab Xr (t := τ) (t' := -5 / 8) (by linarith)
    (by linarith [hτ.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + τ),
      ENNReal.ofReal ρP ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hkfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2, hτ.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + τ - (Xr.T + -5 / 8) = τ + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (τ + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal (ρP / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 *
        (Xr.T + τ - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρP
    (by linarith [hτ.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (τ + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- `d(xₙ, Qₙ,τ) ≤ ρ/4`
  have hQP := hkst τ (hIcc hτ) hτ
  have hxQ : riemannianEDistOf ((X (φ (σ k))).data.S.base.metric (Xr.T + τ)) xn Q ≤
      ENNReal.ofReal (ρ / 4) := by
    have h2 : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn Q <
        ENNReal.ofReal ε + ENNReal.ofReal ε := by
      calc riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn Q
          ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn P +
            riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P Q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add ?_ ?_
            · rw [riemannianEDistOf_comm]
              exact hdist
            · rw [riemannianEDistOf_comm]
              exact hQP.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [← ENNReal.ofReal_add hε0.le hε0.le, show ε + ε = ρ / 4 by rw [hε]; ring] at h2
    exact h2.le
  have hQ2 := hkΛ (c'.toSpaceTime (b, ⟨τ, hIcc hτ⟩)) ⟨(b, ⟨τ, hIcc hτ⟩), ⟨rfl, hτ⟩, rfl⟩
  -- the row `P*` step and the row volume at `T' = Tₖ + τ`
  have hmem := lbvg_row_mem A₀ hA₀ (X (φ (σ k))) eW (h.regular _) (h.kernel_start _)
    (h.pastStartAdd _) (h.pole_after _) hτ hρ0 hρ1 (hkρ τ hτ0) hxQ hQ2
  have hT' : s (φ (σ k)) + 1 / 2 + τ ∈ Icc (s (φ (σ k)) - 1 / 2) (s (φ (σ k))) := by
    constructor <;> linarith only [hτ0.1, hτ0.2, hεw]
  have htm := h.pole_after (φ (σ k))
  exact lbvg_row_volume (X (φ (σ k))) eW (h.kernel_start _) (h.pastStartAdd _)
    (by linarith only [htm]) (fun r hr => h.regular _ ⟨hr.1, by linarith only [hr.2]⟩)
    (h.entropy_lower _) hT' hρ0 hρ1 (hkρ τ hτ0) hmem

/-- **The leaf `linkPort` (κ1b-2-P-Gen), closed**:
`centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_ballVolume` (J360) over the proved
(κ1b-2-i-a-Gen). -/
theorem centredLimitWindowLinkEarlyDriftOfStepCaptureGen (n : ℕ) :
    CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_ballVolume
    (centredLimitWindowLinkBallVolumeGen n)

end RicciFlow.Bamler.Structure
