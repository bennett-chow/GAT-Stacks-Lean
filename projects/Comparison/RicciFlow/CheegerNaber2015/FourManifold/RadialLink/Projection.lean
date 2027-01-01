import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Coordinates

/-! The continuous retraction of every buffered shell onto the true unit link. -/
noncomputable section
open Set Manifold TopologicalSpace Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
variable {Y : Type*} [MetricSpace Y] {b : Y} {a c : ℝ}

theorem markedRadius_unit (z : radialUnitLink b) : markedRadius b z.val = 1 := by
  have h := z.property
  rw [← sq_markedRadius] at h
  nlinarith [markedRadius_pos z.val]

/-- The original unit sphere inside a buffered positive-radius shell. -/
def radialUnitInclusion (ha₁ : a < 1) (hc₁ : 1 < c) (z : radialUnitLink b) : radialShell b a c :=
  ⟨z.val,by change markedRadius b z.val ∈ Ioo a c; rw [markedRadius_unit]; exact ⟨ha₁,hc₁⟩⟩

/-- Every buffered shell retracts continuously onto the genuine compact unit level, by
following radial flow lines. Its restriction to the unit level is the identity. -/
theorem SmoothRadialRegion.exists_unitLink_retraction [ProperSpace Y] (S : SmoothRadialRegion b)
    (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) (hc : c < 4) :
    ∃ P : radialShell b a c → radialUnitLink b, Continuous P ∧
      LeftInverse P (radialUnitInclusion ha₁ hc₁) ∧
      ∀ r ∈ Ioo a c, ∀ z : radialUnitLink b, ∃ x : radialShell b a c,
        markedRadius b x.val = r ∧ P x = z := by
  obtain ⟨D⟩ := S.nonempty_radialDilation (sq_pos_of_pos ha) (show c ^ 2 < 16 by nlinarith)
  let := S.atlas
  let := S.linkAtlas
  let e := D.shellDiffeomorph ha ha₁ hc₁
  refine ⟨fun x => (e.symm x).2,continuous_snd.comp e.symm.continuous,?_,?_⟩
  · intro z
    apply Subtype.ext
    change D.flow (-Real.log (markedRadius b z.val)) z.val = z.val
    rw [markedRadius_unit,Real.log_one,neg_zero,D.zero]
  · intro r hr z
    let R : radialInterval a c := ⟨r,hr⟩
    exact ⟨e (R,z),D.radius_flow_unit ha ha₁ hc₁ R z,congrArg Prod.snd (e.symm_apply_apply _)⟩

end DifferentialGeometry.FourManifold
