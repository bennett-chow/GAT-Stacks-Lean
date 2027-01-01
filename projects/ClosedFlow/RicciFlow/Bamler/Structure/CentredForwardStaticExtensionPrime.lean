/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitProof

/-! # The forward static extension with the dimension binder

`CentredForwardStaticExtensionStatement` (`CentredSplitStaticFiberLimitProof.lean`) omits
`Module.finrank ℝ E = 4`. Its route (Chen's local curvature estimate on the pulled-back
local Ricci flows) needs the charts to be local diffeomorphisms, which holds only when
`dim E = 4`; for `dim E > 4` the hypotheses constrain only a four-dimensional image. This
add-only primed sibling `CentredForwardStaticExtensionStatement'` adds the binder, and the
consumers are re-proved over it (the dimension is already in scope there).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The forward static extension in dimension four** (TeX line 7147): as
`CentredForwardStaticExtensionStatement`, under `Module.finrank ℝ E = 4`. -/
def CentredForwardStaticExtensionStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → CentredForwardStaticExtensionStatement.{u} E

/-- The fiber-limit child over the past fiber limit and the dimension-four forward
extension. -/
theorem centredSplitStaticFiberLimit_of_children'
    (hPast : CentredSplitStaticPastFiberLimitStatement.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement'.{u} E) :
    CentredSplitStaticFiberLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨F⟩ := hPast hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15
  have hwin : ∀ j, Icc ((z j).time - 2) ((z j).time + 2) ⊆ (X j).domain.regular :=
    fun j => centred_window_subset (h1 j) (h3 j) (h6 j)
  have hPL : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set F.Limit, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (F.subsequence i)).data.S.base.metric ((z (F.subsequence i)).time + t))
          (F.chart i x) ≤ a / t + b := by
    intro a ha b hb hb1 K hK
    obtain ⟨δ', hδ', r, hr, hrow⟩ :=
      ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim ha hb hb1
    filter_upwards [F.initial_geometry δ' hδ' r hr K hK] with i hi x hx
    exact hrow (X (F.subsequence i)) _ (hwin _) (F.chart i x) (hi x hx)
  have hreg : ∀ i, Icc ((z (F.subsequence i)).time - 1) ((z (F.subsequence i)).time + 1) ⊆
      (X (F.subsequence i)).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hwin _)
  have hF := hFwd hdim (fun i => X (F.subsequence i)) (fun i => (z (F.subsequence i)).time)
    F.Limit F.metric F.domain F.chart hreg F.domain_open F.exhausts F.chart_smooth
    F.metric_converges_past hPL
  refine ⟨{
    subsequence := F.subsequence
    strictMono := F.strictMono
    Limit := F.Limit
    metric := F.metric
    coordinate := F.coordinate
    coordinate_smooth := F.coordinate_smooth
    basepoint := F.basepoint
    domain := F.domain
    domain_open := F.domain_open
    exhausts := F.exhausts
    chart := F.chart
    chart_smooth := F.chart_smooth
    lift := F.lift
    lift_spec := F.lift_spec
    lift_tendsto := F.lift_tendsto
    metric_converges := ?_
    coordinate_converges := F.coordinate_converges
    ricci_flat := F.ricci_flat
    local_split := F.local_split
    fiber_complete := F.fiber_complete
    fiber_curvature := F.fiber_curvature }⟩
  intro c hc K hKc hK
  obtain ⟨η₁, hη₁, hpast⟩ := F.metric_converges_past c hc K hKc hK
  obtain ⟨η₂, hη₂, hfwd⟩ := hF c hc K hKc hK
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun q => ((hpast q).union (hfwd q)).mono_set ?_⟩
  intro v hv
  rcases le_total v.1 0 with h | h
  · exact Or.inl ⟨⟨by linarith [hv.1.1, min_le_left η₁ η₂], h⟩, hv.2⟩
  · exact Or.inr ⟨⟨h, by linarith [hv.1.2, min_le_right η₁ η₂]⟩, hv.2⟩


/-- **E2″** over the past fiber limit, the dimension-four forward extension and the
blow-down child. -/
theorem centredSplitStaticLimit_of_three_children'
    (hPast : CentredSplitStaticPastFiberLimitStatement.{u} E)
    (hFwd : CentredForwardStaticExtensionStatement'.{u} E)
    (hBlow : CentredBlowDownEntropyStatement.{u} E) :
    CentredSplitStaticLimitStatement.{u} E :=
  centredSplitStaticLimit_of_children (centredSplitStaticFiberLimit_of_children' hPast hFwd)
    hBlow

end RicciFlow.Bamler.Structure
