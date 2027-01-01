import Continuation.SignatureHarmonicSurjectivity.Trace
import Continuation.SignatureSpectralStar.Resolvent

/-! Signed trace on the kernel of the original unbounded L² Hodge Laplacian. -/
noncomputable section
open DifferentialGeometry Manifold Module.End
open IndexTheory IndexTheory.Analysis IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- The actual smooth-form inclusion is a linear equivalence onto the full kernel of the
closed L² Hodge operator. Its inner-product normalization is given below. -/
def harmonicTwoFormL2Equiv (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker ≃ₗ[ℝ] (hodgeLaplacianTwoFormL2 g).ker := by
  let j := smoothFormToAlternatingL2 g 2
  let L := hodgeLaplacianTwoFormL2 g
  let Δ := metricHodgeLaplacianTwoForm g o
  have hj (a : Δ.ker) : j a ∈ L.ker := by
    let q : L.domain := ⟨j a, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o a⟩
    apply L.mem_ker_iff.mpr
    refine ⟨q, rfl, (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o a).trans ?_⟩
    exact (congrArg (fun t => j t) a.property).trans j.map_zero
  let e : Δ.ker →ₗ[ℝ] L.ker := (j.comp Δ.ker.subtype).codRestrict _ hj
  apply LinearEquiv.ofBijective e
  constructor
  · intro a b hab
    exact Subtype.ext (smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val hab))
  · intro v
    obtain ⟨q, hv, hq⟩ := L.mem_ker_iff.mp v.property
    have hs : L q = j 0 := hq.trans j.map_zero.symm
    obtain ⟨α, hα⟩ := exists_smoothForm_of_smooth_hodgeLaplacianTwoFormL2 g q 0 hs
    let r : L.domain := ⟨j α, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩
    have hr : r = q := Subtype.ext hα
    have hΔ : Δ α = 0 := (smoothFormToAlternatingL2_injective g 2)
      ((hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o α).symm.trans
        ((congrArg (fun y : L.domain => L y) hr).trans hs))
    exact ⟨⟨α, hΔ⟩, Subtype.ext (hα.trans hv.symm)⟩

@[simp] theorem harmonicTwoFormL2Equiv_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) :
    (harmonicTwoFormL2Equiv g o α : (tensorL2AlternatingProjection g 2).range) =
      smoothFormToAlternatingL2 g 2 α := rfl

/-- The kernel equivalence preserves the original ordered metric, which in degree two
is twice the canonical exterior L² pairing. -/
theorem harmonicTwoFormL2Equiv_inner
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : (metricHodgeLaplacianTwoForm g o).ker) :
    inner ℝ (harmonicTwoFormL2Equiv g o α) (harmonicTwoFormL2Equiv g o β) =
      2 * metricFormL2Inner g (α : DifferentialForm I M 2) (β : DifferentialForm I M 2) := by
  change inner ℝ (smoothFormToAlternatingL2 g 2 α) (smoothFormToAlternatingL2 g 2 β) = _
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using smoothFormToAlternatingL2_inner g
    (α : DifferentialForm I M 2) (β : DifferentialForm I M 2)

/-- The existing completed Hodge star restricts as a linear isometry to the full closed
harmonic kernel. -/
def metricHodgeStarHarmonicTwoFormL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (hodgeLaplacianTwoFormL2 g).ker ≃ₗᵢ[ℝ] (hodgeLaplacianTwoFormL2 g).ker := by
  let L := hodgeLaplacianTwoFormL2 g
  let S := metricHodgeStarTwoFormL2 g o
  have hp (x) (hx : x ∈ L.ker) : S x ∈ L.ker := by
    rw [hodgeLaplacianTwoFormL2_ker] at hx ⊢
    apply mem_eigenspace_iff.mpr
    change twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o x) = _
    have he : twoFormCurvatureShiftedResolvent g x =
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ • x := mem_eigenspace_iff.mp hx
    rw [← metricHodgeStarL2_shiftedResolvent, he, map_smul]
  let r : Module.End ℝ L.ker := S.toLinearEquiv.toLinearMap.restrict hp
  exact { LinearEquiv.ofInvolutive r (fun x => Subtype.ext
    (metricHodgeStarTwoFormL2_apply_twice g o x)) with norm_map' := fun x => S.norm_map x }

@[simp] theorem metricHodgeStarHarmonicTwoFormL2_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (x : (hodgeLaplacianTwoFormL2 g).ker) :
    (metricHodgeStarHarmonicTwoFormL2 g o x : (tensorL2AlternatingProjection g 2).range) =
      metricHodgeStarTwoFormL2 g o x := rfl

/-- Inclusion into the native L² kernel intertwines both actual harmonic Hodge stars. -/
theorem harmonicTwoFormL2Equiv_star
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicTwoFormL2Equiv g o (metricHodgeStarHarmonicTwoForm g o α) =
      metricHodgeStarHarmonicTwoFormL2 g o (harmonicTwoFormL2Equiv g o α) := by
  apply Subtype.ext
  exact (metricHodgeStarTwoFormL2_smoothForm g o α).symm

/-- The finite-dimensional real trace of the completed star on the unshifted graph kernel
is the trace of the original differential harmonic star. -/
theorem metricHodgeStarHarmonicTwoFormL2_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    LinearMap.trace ℝ (hodgeLaplacianTwoFormL2 g).ker
      (metricHodgeStarHarmonicTwoFormL2 g o).toLinearEquiv.toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let e := harmonicTwoFormL2Equiv g o
  let S := (metricHodgeStarHarmonicTwoForm g o).toLinearMap
  have he : e.conj S = (metricHodgeStarHarmonicTwoFormL2 g o).toLinearEquiv.toLinearMap := by
    ext1 x
    change e (metricHodgeStarHarmonicTwoForm g o (e.symm x)) =
      metricHodgeStarHarmonicTwoFormL2 g o x
    exact (harmonicTwoFormL2Equiv_star g o (e.symm x)).trans
      (congrArg (metricHodgeStarHarmonicTwoFormL2 g o) (e.apply_symm_apply x))
  exact (congrArg (LinearMap.trace ℝ (hodgeLaplacianTwoFormL2 g).ker) he).symm.trans
    (LinearMap.trace_conj' S e)

end IndexTheory.Analysis

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

/-- The tangent-oriented integral intersection signature equals the real trace on the
actual completed harmonic two-form kernel. -/
theorem intersectionSignature_eq_harmonicHodgeStarL2_trace
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      LinearMap.trace ℝ (hodgeLaplacianTwoFormL2 g).ker
        (metricHodgeStarHarmonicTwoFormL2 g o).toLinearEquiv.toLinearMap :=
  (intersectionSignature_eq_harmonicHodgeStar_trace g o).trans
    (metricHodgeStarHarmonicTwoFormL2_trace g o).symm

end Smoothability
