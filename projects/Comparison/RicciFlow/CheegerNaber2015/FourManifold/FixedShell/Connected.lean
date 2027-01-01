/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Native

/-! Connectedness of the punctured regular region from its radial coordinates. -/
noncomputable section
open Set Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y}

/-- Any two points of the punctured four-ball lie in a connected buffered shell. -/
theorem SmoothRadialRegion.connected_puncturedFourBall (S : SmoothRadialRegion b)
    [ConnectedSpace (radialUnitLink b)] : ConnectedSpace (puncturedFourBall b) := by
  let := S.atlas
  let := S.linkAtlas
  refine { toPreconnectedSpace := ?_, toNonempty := ⟨(Classical.arbitrary (radialUnitLink b)).val⟩ }
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  let a := min 1 (min (markedRadius b x) (markedRadius b y)) / 2
  let c := (max 1 (max (markedRadius b x) (markedRadius b y)) + 4) / 2
  have ha : 0 < a :=
    half_pos (lt_min zero_lt_one (lt_min (markedRadius_pos x) (markedRadius_pos y)))
  have ha' : a < min 1 (min (markedRadius b x) (markedRadius b y)) :=
    half_lt_self (lt_min zero_lt_one (lt_min (markedRadius_pos x) (markedRadius_pos y)))
  have hmax : max 1 (max (markedRadius b x) (markedRadius b y)) < 4 :=
    max_lt (by norm_num) (max_lt x.property.2 y.property.2)
  have hc' : max 1 (max (markedRadius b x) (markedRadius b y)) < c := by dsimp [c]; linarith
  have hc : c < 4 := by dsimp [c]; linarith
  have ha₁ := ha'.trans_le (min_le_left ..)
  have hc₁ := (le_max_left ..).trans_lt hc'
  have hx : x ∈ radialShell b a c := ⟨ha'.trans_le ((min_le_right ..).trans (min_le_left ..)),
    ((le_max_left ..).trans (le_max_right ..)).trans_lt hc'⟩
  have hy : y ∈ radialShell b a c := ⟨ha'.trans_le ((min_le_right ..).trans (min_le_right ..)),
    ((le_max_right ..).trans (le_max_right ..)).trans_lt hc'⟩
  obtain ⟨D⟩ := S.nonempty_radialDilation (sq_pos_of_pos ha) (show c ^ 2 < 16 by nlinarith)
  let e := D.shellDiffeomorph ha ha₁ hc₁
  let : ConnectedSpace (radialInterval a c) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (ha₁.trans hc₁))
  let : ConnectedSpace (radialShell b a c) := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace (radialShell b a c))
    (x := (⟨x,hx⟩ : radialShell b a c)) (y := ⟨y,hy⟩) (hf.comp continuous_subtype_val :
      Continuous (f ∘ (Subtype.val : radialShell b a c → _)))

end DifferentialGeometry.FourManifold
