/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutLocalRebaseGenSplit

/-! # (SB-1-Gen) local section of the flow-out map over the time link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (SB-1) `CentredWindowLevelLocalSectionStatementGen E n`
(`CentredWindowLevelFlowOutLocalRebaseGenSplit.lean`), job J381.

`centredWindowLevelLocalSectionGen_of_timeLink` proves (SB-1) over the time link (SR-3-Gen)
`CentredWindowTimeLinkStatementGen` (J362/J371, taken as a hypothesis, not restated).

The section is the chart `cs` itself: its space-time image is open (`isOpenEmbedding`), so the
points `cs(b, τ)` with `cs(b, -1/2)` in the open chart image of
`B_{g(-1/2)}(qs, ε) ∩ [q]` under `c` form (the time-`τ` part of) a neighbourhood of
`cs(bs, τ)`. Such `b` gives `cs(b, -1/2) = c(q', -1/2)` with `q'` in the ball and the component;
the time link gives `yinf(q') = u'(cs(b, τ)) = 0`. No `hfib`, no local isometry argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(SB-1-Gen) over the time link (SR-3-Gen)** (Bamler III lines 7137–7143). The chart `cs`
is its own local section: near `cs(bs, τ)` every time-`τ` point is `cs(b, τ)` with `cs(b, -1/2)`
in the `c`-image of `B(qs, ε) ∩ [q]`, and the time link puts that base point on `{yinf = 0}`. -/
theorem centredWindowLevelLocalSectionGen_of_timeLink {n : ℕ}
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelLocalSectionStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS τ hτ qs hqs _hqs0 cs bs hτs h₁s hIs hbs ε hε
  have hlc : LocallyConnectedSpace c.Carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  -- the open set of admissible base points in `c`
  set N : Set c.Carrier :=
    interior (riemannianBallOf (c.metric (-1 / 2)) qs ε) ∩ connectedComponent q
  have hNo : IsOpen N := isOpen_interior.inter isOpen_connectedComponent
  have hqsN : qs ∈ N :=
    ⟨mem_interior_iff_mem_nhds.mpr (riemannianBallOf_mem_nhds' _ qs hε), hqs⟩
  have hO : IsOpen (c.toSpaceTime '' (N ×ˢ univ)) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hNo.prod isOpen_univ)
  set W : Set cs.Carrier :=
    (fun b => cs.toSpaceTime (b, ⟨-1 / 2, h₁s⟩)) ⁻¹' (c.toSpaceTime '' (N ×ˢ univ))
  have hW : IsOpen W := hO.preimage (cs.isOpenEmbedding_toSpaceTime.continuous.comp
    (by fun_prop : Continuous fun b : cs.Carrier => (b, (⟨-1 / 2, h₁s⟩ : cs.times))))
  have hbsW : bs ∈ W := ⟨(qs, ⟨-1 / 2, hq⟩), ⟨hqsN, trivial⟩, hbs.symm⟩
  have hIcc : Icc τ (-1 / 2) ⊆ cs.times := by rwa [uIcc_of_le hτ.2.le] at hIs
  refine ⟨cs.toSpaceTime '' (W ×ˢ univ),
    (cs.isOpenEmbedding_toSpaceTime.isOpenMap _ (hW.prod isOpen_univ)).mem_nhds
      ⟨(bs, ⟨τ, hτs⟩), ⟨hbsW, trivial⟩, rfl⟩, ?_⟩
  rintro x ⟨⟨b, t⟩, ⟨hbW, -⟩, hbx⟩ hxt hxu
  have htτ : (t : ℝ) = τ := by rw [← hxt, ← hbx]; rfl
  have hbx' : cs.toSpaceTime (b, ⟨τ, hτs⟩) = x := by
    rw [show (⟨τ, hτs⟩ : cs.times) = t from Subtype.ext htτ.symm]
    exact hbx
  obtain ⟨⟨q', t'⟩, ⟨hq'N, -⟩, hq'b⟩ := hbW
  have ht' : (t' : ℝ) = -1 / 2 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq'b
  have hq'b' : cs.toSpaceTime (b, ⟨-1 / 2, h₁s⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) := by
    rw [show (⟨-1 / 2, hq⟩ : c.times) = t' from Subtype.ext ht'.symm]
    exact hq'b.symm
  refine ⟨cs, b, hτs, h₁s, q', hIs, hbx', hq'b', hq'N.2, fun a => ?_,
    interior_subset hq'N.1⟩
  rw [← hT hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' cs b τ hτs h₁s hτ hIcc hq'b' a, hbx']
  exact hxu a

end RicciFlow.Bamler.Structure
