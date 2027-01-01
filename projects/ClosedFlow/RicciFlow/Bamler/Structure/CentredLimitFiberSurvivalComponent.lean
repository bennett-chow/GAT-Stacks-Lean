/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvival

/-! # Child 7a over the component form of forward survival

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7139–7142. The paper proves survival
of the fiber component through `x∞` by an open/closed connectedness argument, not point by
point. `centredLimitFiberSurvival_of_children` (`CentredLimitFiberSurvivalChildren.lean`) used
the single-point 7a-5 (`CentredLimitHalfRadiusChartStatement`), whose forward half Lane C found
to have no route from a radius bound alone (a neck may pinch out). This second assembly replaces
7a-4 and 7a-5 by Lane C's component statement `CentredLimitComponentForwardSurvivalStatement`
(P2, with 7a-4's binders and 7a-5's conclusion); P2 is closed by Lane C over 7a-4 itself, the
centre case of forward survival, and an open/closed child. 7a-5 is OFF-ROUTE for 7a. -/

set_option autoImplicit false

open Set Filter Topology

universe uE u

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 7a over 7a-1, 7a-2, 7a-3 and the component forward survival (P2).** -/
theorem centredLimitFiberSurvival_of_component
    (htie : CentredLimitSplitTieStatement.{u} E)
    (hid : CentredLimitTieIdentitiesStatement.{u} E)
    (htube : CentredLimitFiberTubeStatement.{u} E)
    (hcomp : CentredLimitComponentForwardSurvivalStatement.{u} E) :
    CentredLimitFiberSurvivalStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨κ', hκ', yfun, hT⟩ :=
    htie hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨c, q, hq, hcd, hint, hx, hpre, hcpt⟩ :=
    htube hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT
  obtain ⟨hsm, htc⟩ := hT c hq hint hcd
  have hconv' : CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
      (fun n => p (φ (κ (κ' n)))) (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) := by
    rw [hx]
    exact hconv.comp hκ'
  have hzero : ∀ a, yfun a (c.toSpaceTime (q, ⟨-1 / 2, hq⟩)) = 0 := by
    intro a
    refine tendsto_nhds_unique (htc q _ hconv' a) ?_
    simp only [Function.comp_apply, centredSplitCoord_self]
    exact tendsto_const_nhds
  refine ⟨κ', hκ', c, q, hq, fun a q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)), hcd, hint,
    hx, hsm, fun {_} => hid hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' yfun hT c hq hint hcd, hzero, htc, hcpt, ?_⟩
  intro q' hq' t ht
  have hmem : q' ∈ connectedComponentIn
      {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hq⟩)) = 0} q :=
    hpre.subset_connectedComponentIn hzero subset_rfl hq'
  obtain ⟨c', q'', h₁, hwin, heq⟩ :=
    hcomp hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT c hq hint hcd q hx q' hmem
  have hhalfmem : (-1 / 2 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by norm_num
  exact ⟨c', q'', h₁, hwin ht, (ordConnected_Ioo.uIcc_subset ht hhalfmem).trans hwin, heq⟩

end RicciFlow.Bamler.Structure
