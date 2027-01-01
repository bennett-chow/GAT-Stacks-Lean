import IndexTheory.Integration.SmoothDomainMetric
import DifferentialGeometry.Geometry.Operator.GradientPullback
import DifferentialGeometry.Geometry.Boundary.ExtremumNormal

/-! # Actual domain normals from ambient defining functions -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {n : ℕ} [NeZero n] {K : Set M}

/-- At a regular boundary maximum of an ambient function, the actual domain
normal is the normalized ambient gradient, under the literal inclusion. -/
theorem inclusion_outwardNormal_eq_levelSetOutwardNormal
    (C : SmoothBoundaryAtlas I n K) (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (x : BoundaryManifold (𝓡∂ n) K) (f : M → ℝ),
      MDifferentiableAt I 𝓘(ℝ,ℝ) f x.val.val →
      mfderiv I 𝓘(ℝ,ℝ) f x.val.val ≠ 0 →
      IsLocalMax (f ∘ (Subtype.val : K → M)) x.val →
      mfderiv (𝓡∂ n) I (Subtype.val : K → M) x.val
        (outwardNormal (C.inducedMetric g) x) =
        levelSetOutwardNormal g f x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x f hf hreg hmax
  let gK := C.inducedMetric g
  let fK := f ∘ (Subtype.val : K → M)
  have hinc := C.contMDiff_subtype_val.mdifferentiableAt (x := x.val) (by simp)
  have hnorm := normGradSqFun_eq_of_pullback_inner gK g (Subtype.val : K → M)
    x.val hinc (C.inducedMetric_inner g x.val)
    (C.mfderiv_subtypeVal_bijective x.val).surjective f hf
  have hpos : 0 < normGradSqFun g f x.val.val :=
    lt_of_le_of_ne (normGradSqFun_nonneg g f x.val.val)
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hreg))
  have hposK : 0 < normGradSqFun gK fK x.val := by
    rw [hnorm]
    exact hpos
  have hregK : mfderiv (𝓡∂ n) 𝓘(ℝ,ℝ) fK x.val ≠ 0 := by
    intro hz
    exact (ne_of_gt hposK) (normGradSqFun_eq_zero_iff.mpr hz)
  have hν := outwardNormal_eq_levelSetOutwardNormal_of_isLocalMax gK hmax
    (hf.comp x.val hinc) hregK
  rw [hν,levelSetOutwardNormal_eq gK fK x.val hposK,
    levelSetOutwardNormal_eq g f x.val.val hpos,map_smul]
  rw [mfderiv_gradientFun_eq_of_pullback_inner gK g (Subtype.val : K → M)
    x.val hinc (C.inducedMetric_inner g x.val)
    (C.mfderiv_subtypeVal_bijective x.val).surjective f hf]
  change (Real.sqrt (normGradSqFun gK fK x.val))⁻¹ • gradientFun g f x.val.val =
    (Real.sqrt (normGradSqFun g f x.val.val))⁻¹ • gradientFun g f x.val.val
  rw [hnorm]

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
