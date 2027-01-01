/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalMatrix
import RicciFlow.VolumeDichotomy.SignedTopField

/-! # The smooth gauge trace is the actual total horizontal trace -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- On the simple-top region, the trace in a smooth horizontal gauge is the
sum of the three actual intrinsic values, without any lower eigenframe choice. -/
theorem exterior_horizontal_gauge_trace (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    (ν : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hON : HorizontalOrthonormalFrameAt g ν Y x)
    (hn : ν x = potentialUnitNormal g f x) :
    let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
    μ 2 < μ 0 → (horizontalHodgeSectionalMatrix g Y x).trace = μ 0 + μ 1 + μ 2 := by
  intro μ hgap
  let F : Fin 4 → TangentSpace I x := Fin.cons (ν x) (fun j => Y j x)
  have hF (i j : Fin 4) : g.inner x (F i) (F j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
    · simpa [F] using hON.1
    · simpa [F,g.symm x (ν x) (Y q x),Ne.symm (Fin.succ_ne_zero q)] using hON.2.1 q
    · simpa [F,Fin.succ_ne_zero p] using hON.2.1 p
    · simpa [F] using hON.2.2 p q
  obtain ⟨B,hB⟩ := basis_of_orthonormal_four_frame g x hdim F hF
  have ho (i j : Fin 4) : g.inner x (B i) (B j) = if i = j then 1 else 0 := by
    rw [hB,hB,hF]
  have hBn : B 0 = potentialUnitNormal g f x := (hB 0).trans hn
  have hmat : pointwiseHorizontalHodgeMatrix g x (fun j => B j.succ) =
      horizontalHodgeSectionalMatrix g Y x := by
    ext i j
    simp only [pointwiseHorizontalHodgeMatrix,horizontalHodgeSectionalMatrix,hB,F,Fin.cons_succ]
  have hv := signedPrincipalSpectrum_local_matrix g hdim x B ho 0
  dsimp only at hv
  rw [hBn,hmat] at hv
  have hh := hv hgap
  linarith only [hh.1,hh.2.1]

end RicciFlow.VolumeDichotomy
