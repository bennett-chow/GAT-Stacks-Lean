/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenShiPastBall
import RicciFlow.Bamler.Structure.HLimGenShiPastCurv
import RicciFlow.Bamler.Structure.HLimGenShiTwoSided
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundClosed

/-! # hLim general-`n` port, row 22: the interior Shi producer in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147.
Plan `the project notes`, §2 row 22.

Dimension-`n` copies of the assembly in `CentredForwardInteriorShiProof.lean` and
`CentredForwardShiLeavesProof.lean`:

* `centredForwardInteriorShiGen_of_children`: the consumer from the generic local interior
  Shi estimate `localInteriorShi` and children A and B;
* `centredForwardShiInputGen_of_children`: child A from the past curvature bound and the past
  ball capture;
* `centredForwardCoordinateShiGen_of_children`: child B from the past curvature derivative
  bound and the two-sided coordinate lemma;
* `centredForwardInteriorShiGen_of_jet_ball`: the consumer over the jet child and the ball
  capture (sibling of `centredForwardInteriorShi_of_jet_ball`);
* `centredForwardInteriorShiGen`: the consumer with no input, closing the jet child by
  `chartCurvDerivJetBound` and the ball capture by `centredPastChartBallGen`.

`centredForwardInteriorShi_of_gen_four` recovers the n=4 consumer from the Gen one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow.LocalInteriorShi
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The interior Shi consumer in dimension `n`**, from the local interior Shi estimate and
children A and B (proof of `centredForwardInteriorShi_of_children`). -/
theorem centredForwardInteriorShiGen_of_children {n : ℕ}
    (hA : CentredForwardShiInputStatementGen.{u} E n)
    (hB : CentredForwardCoordinateShiStatementGen.{u} E n) :
    CentredForwardInteriorShiStatementGen.{u} E n := by
  intro hdim hn X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hCurv
  have hin := hA hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast hCurv
  refine hB hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast ?_
  intro K hK
  obtain ⟨η, ρ, Λ, hη, hη2, hρ, hΛ, hev⟩ := hin K hK
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; omega⟩
  refine ⟨η, hη, fun m => ⟨localInteriorShiConst (Module.finrank ℝ E) m Λ ρ (2 * η), ?_⟩⟩
  filter_upwards [hev] with i hi
  intro x hx t ht
  have he : s i + η - 2 * η = s i - η := by ring
  refine localInteriorShi 𝓘(ℝ, E) (X i).data.M (X i).data.S (X i).data.isSolution
    (a := s i - 1) (b := s i + 1) (t₀ := s i + η) (T := 2 * η) hΛ hρ (by linarith)
    (by linarith) (by linarith)
    (fun τ hτ => (X i).domain.regular_subset (hreg i hτ))
    (fun τ hτ => hreg i (Ioo_subset_Icc_self hτ)) (chart i x) ?_ ?_ m (s i + t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (chart i x) ?_
  · rw [he]
    exact (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist _ _)
      continuous_const).isCompact
  · rw [he]
    intro σ hσ y hy
    exact hi x hx σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y hy
  · rw [riemannianEDistOf_self]
    exact zero_le

/-- **Child A in dimension `n`** from the past curvature bound at order `0` and the past ball
capture (proof of `centredForwardShiInput_of_children`). -/
theorem centredForwardShiInputGen_of_children {n : ℕ}
    (hD : CentredPastCurvDerivBoundStatementGen.{u} E n)
    (hball : CentredPastChartBallStatementGen.{u} E n) :
    CentredForwardShiInputStatementGen.{u} E n := by
  intro hdim hn X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hCurv K hK
  obtain ⟨K'', hK'', η₀, hη₀, hcap⟩ :=
    hball hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast K hK
  obtain ⟨η₁, hη₁, hpastD⟩ :=
    hD hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast K'' hK''
  obtain ⟨C₁, hC₁⟩ := hpastD 0
  obtain ⟨C₂, hC₂⟩ := hCurv K'' hK''
  set η : ℝ := min (min η₀ η₁) (1 / 2)
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (by norm_num)
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ρ, hρ, hcapη⟩ := hcap η ⟨hη, hηη₀⟩
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η, ρ, max (max C₁ C₂) 0 + 1, hη, hη2, hρ, ?_, ?_⟩
  · linarith [le_max_right (max C₁ C₂) 0]
  filter_upwards [hcapη, hC₁, hC₂] with i hci hC₁i hC₂i
  intro x hx σ hσ y hy
  obtain ⟨z, hz, rfl⟩ := hci x hx y hy
  rcases le_or_gt σ (s i) with hσs | hσs
  · have h := hC₁i z hz (σ - s i) ⟨by linarith [hσ.1], by linarith⟩
    have hnn : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric σ) (chart i z) := Real.sqrt_nonneg _
    rw [show s i + (σ - s i) = σ by ring,
      ← RicciFlow.Pseudolocality.curvatureNorm_sq_solution, Real.sqrt_sq hnn] at h
    linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) 0]
  · have h := hC₂i z hz (σ - s i) ⟨by linarith, by linarith [hσ.2]⟩
    rw [show s i + (σ - s i) = σ by ring] at h
    linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) 0]

/-- **Child B in dimension `n`** from the past curvature derivative bound and the two-sided
coordinate lemma (proof of `centredForwardCoordinateShi_of_children`). -/
theorem centredForwardCoordinateShiGen_of_children {n : ℕ}
    (hD : CentredPastCurvDerivBoundStatementGen.{u} E n)
    (hT : CentredTwoSidedCoordinateShiStatementGen.{u} E n) :
    CentredForwardCoordinateShiStatementGen.{u} E n := by
  intro hdim hn X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hF
  refine hT hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast ?_
  intro K hK
  obtain ⟨θ, hθ, hFK⟩ := hF K hK
  obtain ⟨η, hη, hDK⟩ :=
    hD hdim hn X s Limit metric domain chart hreg hopen hexh hsm hpast K hK
  refine ⟨min θ η, lt_min hθ hη, fun m => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hFK m
  obtain ⟨C₂, hC₂⟩ := hDK m
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with i h₁ h₂
  intro x hx t ht
  rcases le_or_gt 0 t with h0 | h0
  · exact (h₁ x hx t ⟨h0, ht.2.trans (min_le_left _ _)⟩).trans (le_max_left _ _)
  · exact (h₂ x hx t ⟨(neg_le_neg (min_le_right θ η)).trans ht.1, h0.le⟩).trans
      (le_max_right _ _)

/-- **The interior Shi consumer in dimension `n` over the jet child and the ball capture**
(sibling of `centredForwardInteriorShi_of_jet_ball`). -/
theorem centredForwardInteriorShiGen_of_jet_ball {n : ℕ}
    (hJ : RicciFlow.Analysis.Heat.HamiltonChart.ChartCurvDerivJetBoundStatement.{u} E)
    (hball : CentredPastChartBallStatementGen.{u} E n) :
    CentredForwardInteriorShiStatementGen.{u} E n :=
  centredForwardInteriorShiGen_of_children
    (centredForwardShiInputGen_of_children (centredPastCurvDerivBoundGen_of_jet hJ) hball)
    (centredForwardCoordinateShiGen_of_children (centredPastCurvDerivBoundGen_of_jet hJ)
      centredTwoSidedCoordinateShiGen)

/-- **The interior Shi consumer in dimension `n`, proved**: the jet child is
`chartCurvDerivJetBound` and the ball capture is `centredPastChartBallGen`. -/
theorem centredForwardInteriorShiGen (n : ℕ) : CentredForwardInteriorShiStatementGen.{u} E n :=
  centredForwardInteriorShiGen_of_jet_ball
    (RicciFlow.Analysis.Heat.HamiltonChart.chartCurvDerivJetBound E) centredPastChartBallGen

/-! ## Dimension four -/

/-- The n=4 interior Shi consumer from the Gen one at `n = 4`. -/
theorem centredForwardInteriorShi_of_gen_four : CentredForwardInteriorShiStatement.{u} E :=
  centredForwardInteriorShiStatementGen_four.1 (centredForwardInteriorShiGen 4)

/-- The n=4 Shi input (child A) from the Gen one at `n = 4`. -/
theorem centredForwardShiInput_of_gen_four : CentredForwardShiInputStatement.{u} E :=
  centredForwardShiInputStatementGen_four.1
    (centredForwardShiInputGen_of_children
      (centredPastCurvDerivBoundGen_of_jet
        (RicciFlow.Analysis.Heat.HamiltonChart.chartCurvDerivJetBound E))
      centredPastChartBallGen)

/-- The n=4 coordinate Shi lemma (child B) from the Gen one at `n = 4`. -/
theorem centredForwardCoordinateShi_of_gen_four : CentredForwardCoordinateShiStatement.{u} E :=
  centredForwardCoordinateShiStatementGen_four.1
    (centredForwardCoordinateShiGen_of_children
      (centredPastCurvDerivBoundGen_of_jet
        (RicciFlow.Analysis.Heat.HamiltonChart.chartCurvDerivJetBound E))
      centredTwoSidedCoordinateShiGen)

end RicciFlow.Bamler.Structure
