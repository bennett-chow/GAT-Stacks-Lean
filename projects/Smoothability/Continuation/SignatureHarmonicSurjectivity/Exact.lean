import Continuation.SignatureHarmonicClasses.Classes
import Continuation.SignatureHodgeGreen.Inverse

/-! Exactness of the difference between a closed smooth two-form and its Green projection. -/
noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Module.End
open scoped Manifold ContDiff
open IndexTheory.Analysis

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- A closed smooth Hodge Laplacian on two-forms equals the exterior derivative of its
metric codifferential primitive. -/
theorem exteriorDerivative_codifferential_eq_of_closed_hodgeLaplacian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (β : DifferentialForm I M 2) (h : exteriorDerivative (metricHodgeLaplacianTwoForm g o β) = 0) :
    exteriorDerivative (metricCodifferentialTwoForm g o β) = metricHodgeLaplacianTwoForm g o β := by
  have hp := metricCodifferentialThreeForm_formalAdjoint g o
    (metricHodgeLaplacianTwoForm g o β) (exteriorDerivative β)
  rw [h, metricFormL2Inner_zero_left, metricHodgeLaplacianTwoForm_apply, metricFormL2Inner_add_left,
    metricFormL2Inner_exteriorDerivative_codifferential_eq_zero, zero_add] at hp
  have hz := (metricFormL2Inner_self_eq_zero g _).mp hp.symm
  rw [metricHodgeLaplacianTwoForm_apply, hz, add_zero]

/-- If Green of one smooth form has a smooth representative β, then subtracting the smooth
Laplacian of β gives a harmonic form whose native L² image is the original harmonic projection. -/
theorem harmonic_projection_of_smooth_green
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α)) :
    let h := α - metricHodgeLaplacianTwoForm g o β
    let P := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
    And (smoothFormToAlternatingL2 g 2 h = P.starProjection (smoothFormToAlternatingL2 g 2 α))
      (metricHodgeLaplacianTwoForm g o h = 0) := by
  let j := smoothFormToAlternatingL2 g 2
  let L := hodgeLaplacianTwoFormL2 g
  let Δ := metricHodgeLaplacianTwoForm g o
  let h := α - Δ β
  let P := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  let b : L.domain := ⟨j β, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o β⟩
  let G : L.domain := ⟨twoFormCurvatureGreen g (j α),
    twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g (j α)⟩
  have harg : b = G := Subtype.ext hβ
  have hΔ : j (Δ β) = j α - P.starProjection (j α) :=
    (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o β).symm.trans
      ((congrArg (fun z : L.domain => L z) harg).trans
        (hodgeLaplacianTwoFormL2_twoFormCurvatureGreen g (j α)))
  have hproj : j h = P.starProjection (j α) := by
    change j (α - Δ β) = _
    rw [map_sub, hΔ]
    abel
  refine ⟨hproj, ?_⟩
  let q : L.domain := ⟨j h, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o h⟩
  have hq : (q : (tensorL2AlternatingProjection g 2).range) ∈ L.ker := by
    change j h ∈ (hodgeLaplacianTwoFormL2 g).ker
    rw [hodgeLaplacianTwoFormL2_ker, hproj]
    exact P.starProjection_apply_mem _
  have hz : L q = 0 := L.coe_mem_ker_iff.mp hq
  apply smoothFormToAlternatingL2_injective g 2
  exact (hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o h).symm.trans
    (hz.trans j.map_zero.symm)

/-- A closed two-form with a smooth representative of its actual Green image has the same
de Rham class as its harmonic projection. The exhibited primitive is δβ. -/
theorem exists_harmonic_representative_of_smooth_green
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker)
    (β : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α)) :
    ∃ h : (metricHodgeLaplacianTwoForm g o).ker,
      And (exteriorDerivative (metricCodifferentialTwoForm g o β) =
        (α : DifferentialForm I M 2) - (h : DifferentialForm I M 2))
        (harmonicTwoFormToDeRham g o h = closedFormToDeRham 2 α) := by
  let Δ := metricHodgeLaplacianTwoForm g o
  let h : DifferentialForm I M 2 := (α : DifferentialForm I M 2) - Δ β
  obtain ⟨_, hh⟩ := harmonic_projection_of_smooth_green g o α β hβ
  have hdh : exteriorDerivative h = 0 := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp hh).1
  have hdiff : (α : DifferentialForm I M 2) - h = Δ β := by dsimp only [h]; abel
  have hclosed : exteriorDerivative (Δ β) = 0 := by
    rw [← hdiff]
    change exteriorDerivativeLinearMap 2 ((α : DifferentialForm I M 2) - h) = 0
    rw [map_sub,
      show exteriorDerivativeLinearMap 2 (α : DifferentialForm I M 2) = 0 from α.property,
      show exteriorDerivativeLinearMap 2 h = 0 from hdh, sub_self]
  have he := (exteriorDerivative_codifferential_eq_of_closed_hodgeLaplacian g o β hclosed).trans
    hdiff.symm
  refine ⟨⟨h, hh⟩, he, ?_⟩
  change closedFormToDeRham 2 ⟨h, hdh⟩ = closedFormToDeRham 2 α
  exact ((closedFormToDeRham_eq_iff 1 α ⟨h, hdh⟩).mpr
    ⟨metricCodifferentialTwoForm g o β, he⟩).symm

/-- Surjectivity of the original harmonic-class map follows from smooth realization of the
actual Green solution for closed smooth inputs. -/
theorem harmonicTwoFormToDeRham_surjective_of_smooth_green
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (hG : ∀ α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker,
      ∃ β : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 β =
        twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α)) :
    Function.Surjective (harmonicTwoFormToDeRham g o) := by
  intro c
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 c
  obtain ⟨β, hβ⟩ := hG α
  obtain ⟨h, _, hc⟩ := exists_harmonic_representative_of_smooth_green g o α β hβ
  exact ⟨h, hc⟩

end IndexTheory
