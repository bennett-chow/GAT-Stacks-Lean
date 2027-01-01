import IndexTheory.Hodge.CylindricalEndSignatureAPS
import IndexTheory.EllReg.WeylLocal

/-!
# T1 with Weyl's lemma discharged

`CylindricalEnd.boundarySig_eq_of_apsIndex_ellreg`: the APS index formula for both orientations gives
`boundarySignature o = I − η` and `h_∞ = h(B_ev)`; Weyl's lemma for two-forms is now supplied by
`EllReg.weakHarmonicTwoFormsSmooth_ellreg`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section T1Ellreg

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **The APS signature theorem from the index formula for both orientations** (no regularity
hypotheses): `apsIndexEnd = I − h(B_ev) − η` for `o` and `= −I − h(B_ev) + η` for `−o` give
`boundarySignature o = I − η` and `h_∞ = h(B_ev)`. -/
theorem CylindricalEnd.boundarySig_eq_of_apsIndex_ellreg
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (I η : ℝ) (hA : (C.apsIndexEnd : ℝ) = I - kernelDimEven h oY - η)
    (hA' : ((C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).apsIndexEnd : ℝ) =
        -I - kernelDimEven h oY + η) :
    (boundarySignature o : ℝ) = I - η ∧
      Module.finrank ℝ (LinearMap.range C.limitValue) = kernelDimEven h oY :=
  C.boundarySig_eq_of_apsIndex (EllReg.weakHarmonicTwoFormsSmooth_ellreg g _)
    (EllReg.weakHarmonicTwoFormsSmooth_ellreg g _) I η hA hA'

end T1Ellreg

end IndexTheory

end
