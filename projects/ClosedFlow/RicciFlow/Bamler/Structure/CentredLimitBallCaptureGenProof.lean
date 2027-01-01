/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayGenSplit
import RicciFlow.Bamler.Structure.CentredLimitBallCaptureClosed

/-! # Child 6 (Gen) of the past curvature decay: capture of the past balls

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7143–7146; Bamler II Theorem 9.31.

Target: `CentredLimitBallCaptureStatementGen E n` (`CentredPastCurvatureDecayGenSplit.lean`).
`centredLimitBallCaptureGen` is the line-for-line port of the `n = 4` closure
`centredLimitBallCapture` (`CentredLimitBallCaptureClosed.lean:42`):

* the dimension-free children over bare `LimitRow` sequences are reused unchanged:
  9a-1 `limitRowCylinderImageCapture` (`CentredLimitBallCaptureClosed.lean:32`), 9a-2
  `limitRowFlatImageCurvatureSmall` (`LimitRowFlatImageCurvatureSmallProof.lean:361`) and 9b
  `cylinderCurvatureRadiusFloor` (`CentredLimitBallCaptureChildren.lean:143`, any `E`);
* only the row glue is ported: `CentredPastRows.limitRow ↦ CentredSplitRowsGen.pastLimitRow`
  (row time `sᵢ + 1/2 + σ`), in `centredLimitCylinderCurvatureSmallGen` (port of
  `centredLimitCylinderCurvatureSmall_of_children`,
  `CentredLimitCylinderCurvatureSmallChildren.lean:174`) and in the floor/smallness split (port
  of `centredLimitBallCapture_of_children`, `CentredLimitBallCaptureChildren.lean:235`).

The chart dimension `c.dim = n` is not read: the capture uses only the chart, its flatness and
the smooth convergence.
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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Gen

variable {n : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}

/-- **Child 9a (Gen): `|Rm| → 0` on the past cylinder of static worldlines** (port of
`centredLimitCylinderCurvatureSmall_of_children` at the proved 9a-1 and 9a-2). For every `R`
and `η > 0`, eventually along `φ ∘ κ`, `|Rm| ≤ η` on the time-`(sᵢ - 1/8)` ball `B(pᵢ, R)` over
`[sᵢ - 13/64, sᵢ - 1/64]`. -/
theorem centredLimitCylinderCurvatureSmallGen [NeZero (Module.finrank ℝ E)]
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-5 / 8 : ℝ) ∈ c.times)
    (hct : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times)
    (hcpl : ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
      IsCompact (closure (riemannianBallOf (c.metric t) q' r)))
    (hflat : ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ q', metricRm04At (c.metric t) q' = 0)
    (hconv : CentredLimitPointsConverge C κ (fun _ => -5 / 8) (fun j => p (φ (κ j)))
      (c.toSpaceTime (q, ⟨-5 / 8, hq⟩)))
    (Rb η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ x : (X (φ (κ j))).data.M,
      riemannianEDistOf ((X (φ (κ j))).data.S.base.metric (s (φ (κ j)) - 1 / 8))
        (p (φ (κ j))) x < ENNReal.ofReal Rb →
      ∀ t ∈ Icc (s (φ (κ j)) - 1 / 8 - 5 / 64) (s (φ (κ j)) - 1 / 8 + 7 / 64),
        Real.sqrt (normSq0S ((X (φ (κ j))).data.S.base.metric t) x 4
          ((X (φ (κ j))).data.S.base.rm04 t x)) ≤ η := by
  have hcap : LimitRowCylinderImageCaptureStatement.{u} E := limitRowCylinderImageCapture
  have hsm : LimitRowFlatImageCurvatureSmallStatement.{u} E := limitRowFlatImageCurvatureSmall
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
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
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt
        hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the window `[-45/64, -33/64]` inside the open flat window
  have hint : Icc (-45 / 64 : ℝ) (-33 / 64) ⊆ interior c.times := by
    refine fun t ht => interior_mono hct ?_
    rw [isOpen_Ioo.interior_eq]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstar : ∀ (q' : c.Carrier) (t : ℝ) (ht : t ∈ c.times), t ∈ Icc (-45 / 64 : ℝ) (-33 / 64) →
      c.toSpaceTime (q', ⟨t, ht⟩) ∈ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn
        hcompat :=
    fun q' t ht htI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c.isRegularPoint (q', ⟨t, ht⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint htI))))
        (show t ∈ Ioo (-1 : ℝ) 0 from ⟨by linarith [htI.1], by linarith [htI.2]⟩)
  have hstart : ∀ j, (h.pastLimitRow Y hent (φ (κ j))).shiftStart ≤ -45 / 64 := by
    intro j
    rw [h.pastLimitRow_shiftStart]
    have := h.pastInvGe (φ (κ j))
    linarith
  obtain ⟨Lc, hLc, hLchart, hev⟩ := hcap Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt hS
    hI hIn hcompat Dg c (-5 / 8) (-45 / 64) (-33 / 64) hq ⟨by norm_num, by norm_num⟩ hint hstar
    (hcpl (-5 / 8) ⟨by norm_num, by norm_num⟩) q κ hκ (fun j => p (φ (κ j))) hstart hconv Rb
  have hLstar : Lc ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    intro y' hy'
    obtain ⟨q', t, ht, htI, rfl⟩ := hLchart y' hy'
    exact hstar q' t ht htI
  have hsm' := hsm Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c (-45 / 64) (-33 / 64) hint
    (fun t ht q' => hflat t ⟨by linarith [ht.1], by linarith [ht.2]⟩ q') Lc hLc hLstar hLchart
    η hη
  filter_upwards [hev, hκ.tendsto_atTop.eventually hsm'] with j hj hj2
  intro x hx t ht
  have e1 : (h.pastLimitRow Y hent (φ (κ j))).T + (-5 / 8) = s (φ (κ j)) - 1 / 8 := by
    change s (φ (κ j)) + 1 / 2 + (-5 / 8) = _
    ring
  have hx' : riemannianEDistOf ((h.pastLimitRow Y hent (φ (κ j))).S.base.metric
      ((h.pastLimitRow Y hent (φ (κ j))).T + (-5 / 8))) (p (φ (κ j))) x <
        ENNReal.ofReal Rb := by
    rw [e1]
    exact hx
  obtain ⟨y', hy'L, hy't, hy'map⟩ := hj x hx' (t - s (φ (κ j)) - 1 / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e2 : (h.pastLimitRow Y hent (φ (κ j))).T + (y'.time : ℝ) = t := by
    rw [hy't]
    change s (φ (κ j)) + 1 / 2 + _ = _
    ring
  have hb := hj2 y' hy'L
  rw [e2] at hb
  change Real.sqrt (normSq0S ((X (φ (κ j))).data.S.base.metric t)
    (Dg.map (κ j) y') 4 ((X (φ (κ j))).data.S.base.rm04 t (Dg.map (κ j) y'))) ≤ η at hb
  rw [hy'map] at hb
  exact hb

end Gen

/-- **Child 6 (Gen), proved** (no hypotheses). The smallness clause is
`centredLimitCylinderCurvatureSmallGen` on the smaller window; the floor clause is the proved
`cylinderCurvatureRadiusFloor` at radius `R` applied to it at radius `R + 1` and `η = 1`. -/
theorem centredLimitBallCaptureGen (n : ℕ) : CentredLimitBallCaptureStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c q hq _ hct _ hcpl hflat hconv
  refine ⟨fun Rb => ?_, fun Rb η hη => ?_⟩
  · obtain ⟨ρ₀, hρ₀, hρ⟩ := cylinderCurvatureRadiusFloor (E := E)
    refine ⟨ρ₀, hρ₀, ?_⟩
    filter_upwards [centredLimitCylinderCurvatureSmallGen h hent hlim hκ c q hq hct hcpl hflat
      hconv (Rb + 1) 1 one_pos] with j hj
    have hst := h.pastStartAdd (φ (κ j))
    refine hρ (X (φ (κ j))) (p (φ (κ j))) (s (φ (κ j))) Rb
      ((Icc_subset_Icc ?_ ?_).trans (h.regular (φ (κ j)))) hj
    · linarith
    · linarith
  · filter_upwards [centredLimitCylinderCurvatureSmallGen h hent hlim hκ c q hq hct hcpl hflat
      hconv Rb η hη] with j hj
    intro x hx t ht
    exact hj x hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩

end RicciFlow.Bamler.Structure
