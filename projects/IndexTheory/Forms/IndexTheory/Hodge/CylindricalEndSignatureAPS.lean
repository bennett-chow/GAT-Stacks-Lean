import IndexTheory.Hodge.CylindricalEndLimitBound
import IndexTheory.Hodge.CylindricalEndExtendedClosed

/-!
# T1 without named hypotheses on the end

* `CylindricalEnd.extendedSolutionsClosed`: `ExtendedSolutionsClosed` holds for every cylindrical end.
* `CylindricalEnd.limitValue_finrank_le`: `h_∞ ≤ h(B_ev)`.
* `CylindricalEnd.boundarySig_eq_of_apsIndex`: Weyl's lemma (both orientations) and the APS index formula for both
  orientations give `h_∞ = h(B_ev)` and `boundarySignature = I − η`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section ClosedGeneral

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **The named hypothesis `ExtendedSolutionsClosed` holds** for every cylindrical end. -/
theorem CylindricalEnd.extendedSolutionsClosed (C : CylindricalEnd U Y g o h oY) :
    C.ExtendedSolutionsClosed :=
  fun _ hψ => C.d_eq_zero_of_mem_ext hψ

/-- **`h_∞ ≤ h(B_ev)`** for every cylindrical end. -/
theorem CylindricalEnd.limitValue_finrank_le (C : CylindricalEnd U Y g o h oY) :
    Module.finrank ℝ (LinearMap.range C.limitValue) ≤ kernelDimEven h oY :=
  C.finrank_range_limitValue_le C.extendedSolutionsClosed

end ClosedGeneral

section T1Closed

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

/-- **The APS signature theorem from the index formula for both orientations.** Given Weyl's lemma
for both orientations and `apsIndexEnd = I − h(B_ev) − η` for `o`, `= −I − h(B_ev) + η` for `−o`,
we get `h_∞ = h(B_ev)` and `boundarySignature o = I − η`. -/
theorem CylindricalEnd.boundarySig_eq_of_apsIndex
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hreg : WeakHarmonicTwoFormsSmooth g (interiorOrientation o))
    (hreg' : WeakHarmonicTwoFormsSmooth g (interiorOrientation o.opposite))
    (I η : ℝ) (hA : (C.apsIndexEnd : ℝ) = I - kernelDimEven h oY - η)
    (hA' : ((C.reverse (interiorOrientation o.opposite)
      (fun _ => rfl)).apsIndexEnd : ℝ) =
        -I - kernelDimEven h oY + η) :
    (boundarySignature o : ℝ) = I - η ∧
      Module.finrank ℝ (LinearMap.range C.limitValue) = kernelDimEven h oY :=
  C.boundarySig_eq_of_index hreg hreg' C.extendedSolutionsClosed
    (C.reverse (interiorOrientation o.opposite) (fun _ => rfl)).extendedSolutionsClosed I η hA hA'

end T1Closed

end IndexTheory

end
