import IndexTheory.Geometry.CompactDomainInteriorDiffeomorph
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Metric and orientation of the canonical compact-domain interior identification -/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Manifold DifferentialGeometry.Topology
open IndexTheory.Topology
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
  (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
  (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K)
local notation "U" => interiorOpens (n := 3) (M := K)
local notation "V" => (TopologicalSpace.Opens.mk (interior K) isOpen_interior : Opens M)
local notation "F" => interiorToAmbientDiffeomorph C hzero

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The derivative of the canonical interior diffeomorphism is the derivative of the actual
ambient inclusion, under the standard open-subtype tangent identification. -/
theorem mfderiv_interiorToAmbientDiffeomorph :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold (𝓡 4) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ x : U,
    mfderiv (𝓡 4) (𝓡 4) F x =
      mfderiv (𝓡 4) (𝓡 4) (fun y : U => y.val.val) x := by
  intro _ _ _ _ x
  have he : (Subtype.val : V → M) ∘ F = fun y : U => y.val.val := rfl
  rw [← he]
  exact (DifferentialGeometry.Topology.mfderiv_subtypeVal_comp V F x).symm

/-- The canonical interior diffeomorphism identifies the ambient restricted metric with the
metric pulled back by the actual compact-domain inclusion. -/
theorem interiorToAmbientDiffeomorph_inner
    (g : SmoothRiemannianMetric (𝓡 4) M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold (𝓡 4) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (g₀ : SmoothRiemannianMetric (𝓡 4) U),
    (∀ x v w, g₀.inner x v w = g.inner x.val.val
      (mfderiv (𝓡 4) (𝓡 4) (fun y : U => y.val.val) x v)
      (mfderiv (𝓡 4) (𝓡 4) (fun y : U => y.val.val) x w)) →
    ∀ (x : U) (v w : TangentSpace (𝓡 4) x),
    (g.restrictOpen V).inner (F x) (mfderiv (𝓡 4) (𝓡 4) F x v)
      (mfderiv (𝓡 4) (𝓡 4) F x w) = g₀.inner x v w := by
  intro _ _ _ _ g₀ hg₀ x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_interiorToAmbientDiffeomorph]
  exact (hg₀ x v w).symm

omit [T2Space M] in
/-- The canonical interior diffeomorphism carries the induced boundary-atlas orientation to
the restriction of the original ambient orientation. -/
theorem interiorToAmbientDiffeomorph_orientation
    (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold (𝓡 4) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ x : U,
    Orientation.map (Fin 4)
      (((interiorToAmbientDiffeomorph C hzero).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((interiorOrientation (C.orientation o)).orientation x) =
        (o.restrictOpen V).orientation (F x) := by
  intro _ _ _ _ x
  have hval := hasMFDerivAt_val_interiorOpens (n := 3) (K := K) x
  have hvalK : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) x.val :=
    (C.contMDiff_subtype_val x.val).mdifferentiableAt (by simp)
  have hιd : mfderiv (𝓡 4) (𝓡 4) (fun y : U => y.val.val) x =
      mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) x.val := by
    have he := mfderiv_comp x hvalK hval.mdifferentiableAt
    rw [hval.mfderiv] at he
    exact he
  have hL : (((interiorToAmbientDiffeomorph C hzero).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
      (C.inclusionDifferentialEquiv x.val).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 4) (𝓡 4) F x v = _
    rw [mfderiv_interiorToAmbientDiffeomorph, hιd]
    rfl
  rw [hL]
  exact C.orientation_map_inclusion o x.val

end IndexTheory
end
