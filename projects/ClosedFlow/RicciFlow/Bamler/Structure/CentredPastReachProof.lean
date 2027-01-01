/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLimitChildren

/-! # Child (R) of (S1′), proved: past regular points are reached within `C`

Bamler III, arXiv:2009.03243v2, Theorem 15.50 and lines 7127–7131; Bamler II Theorem 9.31(c).
`centredPastReach` proves `CentredPastReachStatement` (`CentredPastTiedLimitChildren.lean`).

Route: on the window `(t(x) - 1, 0)` (`IsLimitRowSlabLimit.exists_setting_restrict`), the proved
glued maps tied to the convergence (`limitRowSpacetimeGlueAlongTendsto_of_core` over
`limitRowGlueMapsCoreTendsto'` and `limitRowGlueFloorsWorldline`) give, along a further
subsequence of `σ`, row points converging within `C` to `x` at the slab times
`max (t(x), shiftStartₖ)`; these equal `t(x)` on a tail (`shiftStart → -∞`), and the tail is the
reaching subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (R), proved.** Every past regular point is reached within `C` along a further
subsequence of any subsequence. -/
theorem centredPastReach : CentredPastReachStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ x hx
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hs0 : (x.time : ℝ) < 0 := by linarith [hx.2]
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim ((x.time : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hIw := hS.ordConnected_times
  have hInw := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcw := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim
    ((x.time : ℝ) - 1) N hlt hS hIw hInw hcw σ hσ
  -- the slab starts along `σ ∘ ns` tend to `-∞` and are negative
  let st : ℕ → ℝ := fun k => (h.limitRow Y hent (φ (σ (ns k)))).shiftStart
  have hst : Tendsto st atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot _ htol).comp (hlim.1.comp (hσ.comp hns)).tendsto_atTop
  have hneg : ∀ k, st k < 0 := fun k => by
    change (h.limitRow Y hent (φ (σ (ns k)))).shiftStart < 0
    rw [h.limitRow_shiftStart]
    have := h.inv_ge (φ (σ (ns k)))
    linarith
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hst.eventually (eventually_le_atBot (x.time : ℝ)))
  let sk : ℕ → ℝ := fun k => max (x.time : ℝ) (st k)
  have hsk : ∀ k, N' ≤ k → sk k = x.time := fun k hk => max_eq_left (hN' k hk)
  have hskt : Tendsto sk atTop (𝓝 (x.time : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N', fun k hk => (hsk k hk).symm⟩)
  have h1 := hpt x hx.1 ⟨by linarith, hs0⟩ sk hskt fun k =>
    ⟨le_max_right _ _, max_lt hs0 (hneg k)⟩
  have h1' : CentredLimitPointsConverge C (σ ∘ ns) sk (fun k => D'.map k x) x := h1
  have hθ : StrictMono fun n : ℕ => n + N' := fun _ _ hab => Nat.add_lt_add_right hab N'
  have h2 := h1'.comp hθ
  have h3 : sk ∘ (fun n : ℕ => n + N') = fun _ => (x.time : ℝ) :=
    funext fun n => hsk _ (Nat.le_add_left _ _)
  rw [h3] at h2
  exact ⟨fun n => ns (n + N'), hns.comp hθ, _, h2⟩

/-- **(S1′) over the window child (W) alone**: `centredPastTiedLimit'_of_children` with the
proved reach child `centredPastReach`. -/
theorem centredPastTiedLimit'_of_window (hW : CentredPastWindowTiedLimitStatement.{u} E) :
    CentredPastTiedLimitStatement'.{u} E :=
  centredPastTiedLimit'_of_children hW centredPastReach

end RicciFlow.Bamler.Structure
