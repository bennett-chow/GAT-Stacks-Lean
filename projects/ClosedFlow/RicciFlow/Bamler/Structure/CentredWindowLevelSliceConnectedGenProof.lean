/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit

/-! # (SR-1-Gen) proved: the level part of the window component is preconnected

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines 7131
and 7141 (`ℛ_{<-1/2} ≅ ℛ' × ℝ^{n-2}`, the level set `ℛ'⁰` read at time `-5/8`). Target: the
frozen child (SR-1-Gen) `CentredWindowLevelSliceConnectedStatementGen`
(`CentredWindowLevelSurvivorReachGenSplit.lean`), job J373.

## Proof

Let `S` be the window component at time `-5/8` and `L = S ∩ {u' = 0}`.

* `exists_windowSliceComponentGen_action`: the slice action preserves `S`. A point `z ∈ S` is a
  window survivor through its own window chart, so (AC-T-Gen) `centredWindowSurvivorTranslateGen`
  (J340) makes `Ψ_v(z)` a window survivor; its time is `-5/8`, so its time-`-5/8` point, which
  lies in `S`, is `Ψ_v(z)` itself.
* `isPreconnected_windowLevelSliceGen`: the retraction `r(z) = Ψ_{-u'(z)}(z)` of `S` is
  continuous (the inclusion `S → ℛ` is an embedding; `continuousOn`, `continuousOn_coord`),
  lands in `L` (`shift`) and fixes `L` (`zero`), so `L = r(S)` is the image of the preconnected
  `S = connectedComponentIn …`.

Only the fields of `IsPastSpacetimeSplittingGen` are used: no row binder, tie, `hLim`,
`CanonicalSplittingRegularity`, curvature decay, `hstar` or `NashRowOriginalRadius*`.
`centredWindowLevelSurvivorReachGen_of_reachClopen_timeLink` closes (ii-a-Gen) over SR-2, SR-3.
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

section Retraction

variable {n : ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {u' : Fin (n - 2) → R.flow.SpaceTime → ℝ}
  {Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t}

/-- **The slice action preserves the window component** ((AC-T-Gen) read at time `-5/8`): for
`z ∈ S` and `v ∈ ℝ^{n-2}`, `Ψ_v(z)` is the space-time point of a point of `S`. -/
theorem exists_windowSliceComponentGen_action (hS : IsPastSpacetimeSplittingGen R.flow u' Ψ)
    (x₀ : SliceManifold R.flow (-5 / 8) n) (z : windowSliceComponentGen R.flow x₀)
    (v : EuclideanSpace ℝ (Fin (n - 2))) :
    ∃ z' : windowSliceComponentGen R.flow x₀,
      (((z' : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) =
        pastSliceActionPointGen Ψ v
          (((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) := by
  set zt : R.flow.SpaceTime :=
    (((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) with hzt
  have htime : (zt.time : ℝ) = -5 / 8 := by rw [hzt, SliceManifold.time_val]
  have hlt : (zt.time : ℝ) < -1 / 2 := by rw [htime]; norm_num
  have hzP : zt ∈ pastRegularPart R.flow :=
    ⟨((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2, hlt⟩
  obtain ⟨c', b, h₁, hJ, hb⟩ := windowSliceComponentGen_subset R.flow x₀ z.2
  have hsurv : ((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) ∈
      windowSurvivorSetGen x₀ :=
    ⟨c', b, ⟨-5 / 8, h₁⟩, h₁, z, hJ, hb, hb⟩
  obtain ⟨c'', b'', τ, h₂, x, -, hτe, hx⟩ :=
    centredWindowSurvivorTranslateGen R u' Ψ hS x₀ _ hsurv hlt v (hS.regular zt hzP v)
  have hτ : (τ : ℝ) = -5 / 8 :=
    (congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hτe).trans htime
  have hτ' : τ = ⟨-5 / 8, h₂⟩ := Subtype.ext hτ
  refine ⟨x, ?_⟩
  rw [← hx, ← hτ']
  exact hτe

/-- **(SR-1-Gen) for one past splitting**: the level part `L = S ∩ {u' = 0}` of the window
component is preconnected, as the image of `S` under the continuous retraction
`z ↦ Ψ_{-u'(z)}(z)`. -/
theorem isPreconnected_windowLevelSliceGen (hS : IsPastSpacetimeSplittingGen R.flow u' Ψ)
    (x₀ : SliceManifold R.flow (-5 / 8) n) :
    IsPreconnected (windowLevelSliceGen x₀ u') := by
  let ι : windowSliceComponentGen R.flow x₀ → R.flow.SpaceTime := fun z =>
    (((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)
  have hι : Topology.IsEmbedding ι :=
    (Topology.IsEmbedding.subtypeVal.comp SliceManifold.isEmbedding_val).comp
      Topology.IsEmbedding.subtypeVal
  have hιP : ∀ z, ι z ∈ pastRegularPart R.flow := fun z => by
    refine ⟨((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2, ?_⟩
    change ((((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) :
      R.flow.SpaceTime).time : ℝ) < -1 / 2
    rw [SliceManifold.time_val]
    norm_num
  have hvc : ContinuousOn (windowVecGen u') (pastRegularPart R.flow) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (n - 2) => ℝ)).comp_continuousOn
      (continuousOn_pi.2 fun a => hS.continuousOn_coord a)
  have hgc : ContinuousOn (fun x => pastSliceActionPointGen Ψ (-windowVecGen u' x) x)
      (pastRegularPart R.flow) :=
    hS.continuousOn.comp (hvc.neg.prodMk continuousOn_id) fun x hx => ⟨mem_univ _, hx⟩
  choose r hr using fun z : windowSliceComponentGen R.flow x₀ =>
    exists_windowSliceComponentGen_action hS x₀ z (-windowVecGen u' (ι z))
  have hr' : ∀ z, ι (r z) = pastSliceActionPointGen Ψ (-windowVecGen u' (ι z)) (ι z) := hr
  have hrc : Continuous r := by
    refine hι.continuous_iff.2 ?_
    have hcomp : ι ∘ r = (fun x => pastSliceActionPointGen Ψ (-windowVecGen u' x) x) ∘ ι :=
      funext hr'
    rw [hcomp]
    exact hgc.comp_continuous hι.continuous hιP
  have : PreconnectedSpace (windowSliceComponentGen R.flow x₀) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hrange : range r = windowLevelSliceGen x₀ u' := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine fun a => ?_
      change u' a (ι (r w)) = 0
      rw [hr' w, hS.shift _ (hιP w)]
      simp [windowVecGen]
    · intro hz
      have hz' : ∀ a, u' a (ι z) = 0 := hz
      refine ⟨z, hι.injective ?_⟩
      rw [hr' z]
      have h0 : windowVecGen u' (ι z) = 0 := by
        ext a
        simp [windowVecGen, hz' a]
      rw [h0, neg_zero]
      change (⟨(ι z).time, Ψ (ι z).time 0 (ι z).point⟩ : R.flow.SpaceTime) = ι z
      rw [hS.zero _ (hιP z)]
  rw [← hrange]
  exact isPreconnected_range hrc

end Retraction

/-- **(SR-1-Gen) proved**: `CentredWindowLevelSliceConnectedStatementGen` holds; only the past
splitting `hS` is used (`isPreconnected_windowLevelSliceGen`). -/
theorem centredWindowLevelSliceConnectedGen {n : ℕ} :
    CentredWindowLevelSliceConnectedStatementGen.{u} E n := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ hS
  exact isPreconnected_windowLevelSliceGen hS _

/-- **(ii-a-Gen) over (SR-2-Gen) and (SR-3-Gen)**: (SR-1-Gen) is proved. -/
theorem centredWindowLevelSurvivorReachGen_of_reachClopen_timeLink {n : ℕ}
    (h2 : CentredWindowLevelSliceReachClopenStatementGen.{u} E n)
    (h3 : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSurvivorReachStatementGen.{u} E n :=
  centredWindowLevelSurvivorReachGen_of_children centredWindowLevelSliceConnectedGen h2 h3

end RicciFlow.Bamler.Structure
