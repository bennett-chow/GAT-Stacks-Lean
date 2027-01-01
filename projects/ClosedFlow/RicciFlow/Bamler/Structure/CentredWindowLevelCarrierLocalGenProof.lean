/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelCarrierComponentGenSplit

/-! # (LC-l-Gen) local level transport over the time link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
(`Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}` locally). Target: (LC-l-Gen) `CentredWindowLevelCarrierLocalStatementGen`
(`CentredWindowLevelCarrierComponentGenSplit.lean`), job J405.

`centredWindowLevelCarrierLocalGen_of_timeLink` proves (LC-l-Gen) over the time link (SR-3-Gen)
`CentredWindowTimeLinkStatementGen` (taken as a hypothesis, not restated).

The images of `c'` and `c` are open (`isOpenEmbedding_toSpaceTime`), so their inverses are
continuous on the images. On the open set `U` of carrier points `x''` with `P(x'') = c'(β(x''), t₁)`
and `c'(β(x''), -1/2) = c(f(x''), -1/2)`, the maps `β` and `f` are continuous; `V` is the
connected component of `x` in `U` (the carrier is locally connected) and `L = f(V)`. Injectivity
gives `f(x) = σ₀`; `shift` gives `u'(P(x'')) = 0` and the time link gives `yinf(f(x'')) = 0`.

`centredWindowLevelCarrierComponentGen_of_timeLink_bounded`: (LC-Gen) over SR-3 and SB-A only.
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

/-- A regular chart has an inverse on its (open) space-time image that is continuous there and
reads off the carrier point at any prescribed chart time. -/
theorem regularChart_exists_inverse_on_range {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (p₀ : c.Carrier × c.times) :
    ∃ r : F.SpaceTime → c.Carrier × c.times, ContinuousOn r (range c.toSpaceTime) ∧
      (∀ p, r (c.toSpaceTime p) = p) ∧
      ∀ z ∈ range c.toSpaceTime, ∀ (t : ℝ) (ht : t ∈ c.times), (z.time : ℝ) = t →
        c.toSpaceTime ((r z).1, ⟨t, ht⟩) = z := by
  have : Nonempty (c.Carrier × c.times) := ⟨p₀⟩
  refine ⟨(c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime).symm, ?_,
    fun p => c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_left_inv _, ?_⟩
  · have h :=
      (c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime).continuousOn_symm
    rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  · intro z hz t ht hzt
    have h := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv _ hz
    set w := (c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime).symm z
    have hwt : (w.2 : ℝ) = t := by
      rw [← hzt, ← h, RegularChart.toSpaceTime_time]
    rw [show (⟨t, ht⟩ : c.times) = w.2 from Subtype.ext hwt.symm]
    exact h

/-- **(LC-l-Gen) over the time link (SR-3-Gen)** (Bamler III line 7142). Near `x`, the
projection `P` stays in the open image of `c'`, and the end of the `c'`-worldline in the open
image of `c(·, -1/2)`; the connected component `V` of `x` in that open set and `L = f(V)` work,
`f` the continuous base-point map. `shift` gives `u'(P(x'')) = 0`, the time link `yinf = 0`. -/
theorem centredWindowLevelCarrierLocalGen_of_timeLink {n : ℕ}
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelCarrierLocalStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS t₁ ht₁ ht₁w hIo x c' b ht h₁ σ₀ hI' hb1 hbt
  have hlc : LocallyConnectedSpace c.Carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  have ho₁ : t₁ ∈ c.openTimes := hIo ⟨le_rfl, ht₁w.2.le⟩
  have hPc := continuous_windowLevelProjGen c hS ht₁ ho₁ ht₁w.2
  obtain ⟨r', hr'c, hr'l, hr'r⟩ := regularChart_exists_inverse_on_range c' (b, ⟨t₁, ht⟩)
  obtain ⟨r, hrc, hrl, hrr⟩ := regularChart_exists_inverse_on_range c (σ₀, ⟨-1 / 2, hq⟩)
  set P := windowLevelProjGen c u' Ψ ht₁ with hPdef
  have hPt : ∀ x'', ((P x'').time : ℝ) = t₁ := fun _ => rfl
  -- the open set `U`
  set U₁ : Set c.Carrier := P ⁻¹' range c'.toSpaceTime with hU₁
  have hU₁o : IsOpen U₁ := c'.isOpen_range_toSpaceTime.preimage hPc
  have hβc : ContinuousOn (fun x'' => (r' (P x'')).1) U₁ :=
    continuous_fst.comp_continuousOn (hr'c.comp hPc.continuousOn fun _ hz => hz)
  have hgc : ContinuousOn (fun x'' => c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩)) U₁ :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (hβc.prodMk continuousOn_const)
  set U : Set c.Carrier :=
    U₁ ∩ (fun x'' => c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩)) ⁻¹' range c.toSpaceTime
    with hUdef
  have hUo : IsOpen U := hgc.isOpen_inter_preimage hU₁o c.isOpen_range_toSpaceTime
  have hfc : ContinuousOn
      (fun x'' => (r (c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩))).1) U :=
    continuous_fst.comp_continuousOn (hrc.comp (hgc.mono inter_subset_left) fun _ hz => hz.2)
  -- the two identities on `U`
  have hβ : ∀ x'' ∈ U, c'.toSpaceTime ((r' (P x'')).1, ⟨t₁, ht⟩) = P x'' := fun x'' hx'' =>
    hr'r _ hx''.1 t₁ ht (hPt x'')
  have hf : ∀ x'' ∈ U, c.toSpaceTime ((r (c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩))).1,
      ⟨-1 / 2, hq⟩) = c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩) := fun x'' hx'' =>
    hrr _ hx''.2 _ hq rfl
  -- `x ∈ U`, `β(x) = b`, `f(x) = σ₀`
  have hβx : (r' (P x)).1 = b := by
    rw [← hbt, hr'l]
  have hxU : x ∈ U := by
    refine ⟨⟨_, hbt⟩, ?_⟩
    change c'.toSpaceTime ((r' (P x)).1, ⟨-1 / 2, h₁⟩) ∈ range c.toSpaceTime
    rw [hβx, hb1]
    exact mem_range_self _
  have hfx : (r (c'.toSpaceTime ((r' (P x)).1, ⟨-1 / 2, h₁⟩))).1 = σ₀ := by
    rw [hβx, hb1, hrl]
  -- the level condition
  have hlev : ∀ x'' ∈ U, ∀ a,
      yinf a (r (c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩))).1 = 0 := by
    intro x'' hx'' a
    rw [← hT hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
      hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
      hgr hhe ξ hξ u' Ψ htie' hS _ c' (r' (P x'')).1 t₁ ht h₁ ht₁w hI' (hf x'' hx'').symm a,
      hβ x'' hx'', hPdef]
    unfold windowLevelProjGen
    rw [hS.shift _ (regularChart_mem_pastRegularPart c ht₁ ho₁ ht₁w.2 x'')]
    simp [windowVecGen]
  refine ⟨connectedComponentIn U x, (hUo.connectedComponentIn).mem_nhds
    (mem_connectedComponentIn hxU),
    (fun x'' => (r (c'.toSpaceTime ((r' (P x'')).1, ⟨-1 / 2, h₁⟩))).1) '' connectedComponentIn U x,
    isPreconnected_connectedComponentIn.image _ (hfc.mono (connectedComponentIn_subset _ _)),
    ⟨x, mem_connectedComponentIn hxU, hfx⟩, ?_, fun x'' hx'' => ?_⟩
  · rintro _ ⟨x'', hx'', rfl⟩ a
    exact hlev x'' (connectedComponentIn_subset _ _ hx'') a
  · have hx''U := connectedComponentIn_subset _ _ hx''
    exact ⟨_, ⟨x'', hx'', rfl⟩, (r' (P x'')).1, (hf x'' hx''U).symm, hβ x'' hx''U⟩

/-- **(LC-Gen) over SR-3 and SB-A only**: (LC-l-Gen) is proved over SR-3. -/
theorem centredWindowLevelCarrierComponentGen_of_timeLink_bounded {n : ℕ}
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n) :
    CentredWindowLevelCarrierComponentStatementGen.{u} E n :=
  centredWindowLevelCarrierComponentGen_of_local hTL hA
    (centredWindowLevelCarrierLocalGen_of_timeLink hTL)

end RicciFlow.Bamler.Structure
