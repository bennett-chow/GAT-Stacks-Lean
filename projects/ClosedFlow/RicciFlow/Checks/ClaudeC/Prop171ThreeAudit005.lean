import RicciFlow.Bamler.Structure.Prop171StepThreeShiftedRowChildren
import DifferentialGeometry.Topology.Manifold.OrientationCover

/-! Audit (Lane C): child (a) `OrientedRegularShiftedRowThreeStatement` over (a1) the shift to an
earlier regular pole and (a2) the orientation cover of a regular-slab row. Axioms, the
banned-fragment closure scan (fragments of `Prop171ThreeAudit004.lean`), and two refutation
checks for (a2): the numeric side conditions of the cover lemmas, and the universe of the
orientation cover. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.orientedRegularShiftedRowThree_of_children

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "thm_2_5", "RadiusTransfer", "NashTransfer",
    "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "thm214Nash", "NullEvery",
    "Unif", "LimitRegularFlatGen", "limitRegularFlatGen", "LimitFromStrongSplitting",
    "limitFromStrongSplitting", "Thm1550", "thm1550", "WorkingAssumption", "workingAssumption",
    "EpsRegCodimTwo", "epsRegCodimTwo", "Prop161", "prop161", "WindowNull", "AgeCompat",
    "StaticChart", "WorldlineBackward", "worldlineComplete",
    "Enlarged", "RadiusFloor", "WindowCurvatureBound", "CurvatureDecay"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits: {hits.toList}"

#banned_scan RicciFlow.Bamler.Structure.orientedRegularShiftedRowThree_of_children

namespace RicciFlowToy.Prop171ThreeAudit005

open Set RicciFlow.Bamler.Structure DifferentialGeometry.CheegerGromovCompactness

/-- (a2) side conditions: for `η ∈ (0, 1)` a kernel start before `splittingStart T η 1` is
before `T - 1` (`entropy_le_coverOnRegularSlab`) and strictly before `T` (`coverOnRegularSlab`). -/
theorem kernelStart_side_conditions {a T η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (ha : a ≤ splittingStart T η 1) : a ≤ T - 1 ∧ a < T := by
  have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη.2.le
  have h1 : a ≤ T - 1 := by
    refine ha.trans ?_
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  exact ⟨h1, h1.trans_lt (sub_lt_self T one_pos)⟩

/-- Parent side condition: `δ ∈ (0, 1/4)` gives `2δ ∈ (0, 1)`. -/
theorem two_mul_mem {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, by linarith⟩

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth

open DifferentialGeometry.Topology.Manifold in
/-- (a2) universes: the orientation cover of a row carrier in `Type u` over
`EuclideanSpace ℝ (Fin n) : Type` is again in `Type u`. -/
example (n : ℕ) (W : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n))) : Type u :=
  tangentOrientationCover (M := W.data.M) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

end RicciFlowToy.Prop171ThreeAudit005
