import RicciFlow.VolumeDichotomy.SignedPlaneTensorConstruction
import RicciFlow.VolumeDichotomy.ShrinkerPullback

/-! # Constructed smooth representatives for the moving potential plane -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Apply the normal-complement formula to a genuine smooth field. It is
orthogonal projection wherever the smooth normal representative is unit. -/
def normalComplementSmoothField (g : SmoothRiemannianMetric I M)
    (ν Y : SmoothTangentField (I := I) (M := M)) :
    SmoothTangentField (I := I) (M := M) := by
  have hφ : ContMDiff I 𝓘(ℝ) ∞ (fun y => g.inner y (Y y) (ν y)) := by
    intro x
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricTensorField g) ![Y,ν] x
    convert hh using 1
    funext y
    simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun y => Y y - (g.inner y (Y y) (ν y)) • ν y,
    Y.contMDiff.sub_section (hφ.smul_section ν.contMDiff)⟩

/-- Every horizontal tangent vector has a smooth local horizontal
representative; this is constructed, rather than imposed as frame data. -/
theorem exists_smooth_horizontal_representative
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1)
    (U : TangentSpace I x) (hU : g.inner x U (ν x) = 0) :
    ∃ Y : SmoothTangentField (I := I) (M := M), Y x = U ∧
      (fun y => g.inner y (Y y) (ν y)) =ᶠ[nhds x] fun _ => 0 := by
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  refine ⟨normalComplementSmoothField g ν Y,?_,?_⟩
  · change Y x - (g.inner x (Y x) (ν x)) • ν x = U
    rw [hY,hU,zero_smul,sub_zero]
  · filter_upwards [hν] with y hy
    change g.inner y (Y y - (g.inner y (Y y) (ν y)) • ν y) (ν y) = 0
    simp [hy]

/-- On the actual regular potential locus the smooth normal representative
and smooth horizontal representatives always exist. -/
theorem exists_smooth_potential_normal_and_horizontal_representative
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hpos : 0 < normGradSqFun g f x)
    (U : TangentSpace I x) (hU : g.inner x U (potentialUnitNormal g f x) = 0) :
    ∃ ν Y : SmoothTangentField (I := I) (M := M),
      (fun y => ν y) =ᶠ[nhds x] potentialUnitNormal g f ∧
      Y x = U ∧ (fun y => g.inner y (Y y) (ν y)) =ᶠ[nhds x] fun _ => 0 := by
  obtain ⟨ν,hν⟩ := potentialUnitNormal_exists_smooth_representative g f x hpos
  have hp : ∀ᶠ y in nhds x, 0 < normGradSqFun g f y :=
    (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  have hu : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1 := by
    filter_upwards [hν,hp] with y hy hpy
    rw [hy]
    exact potentialUnitNormal_unit g f y hpy
  obtain ⟨Y,hY,hhor⟩ := exists_smooth_horizontal_representative g ν x hu U
    (by simpa only [hν.self_of_nhds] using hU)
  exact ⟨ν,Y,hν,hY,hhor⟩

/-- Pointwise horizontal first-order identity for the actual Hodge tensor.
All required test fields are constructed from their tangent vectors. -/
theorem metricNabla_signedPlaneTensor_horizontal_at
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hν : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1)
    (D U V : TangentSpace I x)
    (hU : g.inner x U (ν x) = 0) (hV : g.inner x V (ν x) = 0) :
    let N := metricCov g (fun y => ν y) x D
    metricNabla0S g (signedPlaneTensor g ν) x ![D,U,V] =
      metricNabla0S g (horizontalEinsteinCurvatureTensor g ν) x ![D,U,V] -
      g.inner x U N * horizontalEinsteinCurvatureTensor g ν x ![ν x,V] -
      g.inner x V N * horizontalEinsteinCurvatureTensor g ν x ![U,ν x] := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x D
  obtain ⟨Y,hY,hhorY⟩ := exists_smooth_horizontal_representative g ν x hν U hU
  obtain ⟨Z,hZ,hhorZ⟩ := exists_smooth_horizontal_representative g ν x hν V hV
  simpa only [signedPlaneTensor,hX,hY,hZ] using
    metricNabla_normalComplementTwoTensor_horizontal g
      (horizontalEinsteinCurvatureTensor g ν) ν X Y Z x hhorY hhorZ

end RicciFlow.VolumeDichotomy
