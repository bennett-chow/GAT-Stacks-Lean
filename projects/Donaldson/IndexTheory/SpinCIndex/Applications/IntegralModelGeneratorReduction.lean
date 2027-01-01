import IndexTheory.SpinCIndex.Applications.IntegralTangentChartOrientation4
import IndexTheory.Donaldson.IntersectionForm

/-!
# Exact reduction of the original fundamental-class predicate to model primitivity

The local integral class is a generator precisely when the fixed original
coefficient-one model simplex is. Consequently an original tangent-chart calibrated absolute
four-class satisfies the original Donaldson predicate exactly when that
model is primitive, unless the manifold is empty. This exposes the remaining
mathematical obligation; it does not assume or prove it unconditionally.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralModelGeneratorReduction
open IntegralParamOrientation IntegralModelSimplex LocalHomologyTransition OrientedBallLocalHomology

theorem orientedModelLocalClass_generator_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (o : ManifoldOrientation I M (m + 1)) (x : M) :
    Function.Bijective (fun z : ℤ => z • orientedModelLocalClass o x) ↔
      Function.Bijective (fun z : ℤ => z • integralModelSimplex m) := by
  obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o x
  have h0 : (0 : Fin (m + 1) → ℝ) ∈ ψ.domain :=
    ψ.closedBall_subset (Metric.mem_closedBall_self (by norm_num))
  have hx : x ∈ ψ.imageOpens := ⟨0, h0, hψ⟩
  let L := (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).toLinearEquiv
  have hL : L (orientedModelLocalClass o x) = integralModelSimplex m :=
    orientedModelLocalClass_normalized o ψ x hx
  have h := Function.Bijective.of_comp_iff' L.bijective (fun z : ℤ => z • orientedModelLocalClass o x)
  simpa only [Function.comp_def, map_zsmul, hL] using h.symm

local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

theorem isFundamentalClass4_iff_model_generator
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hcal : IntegralTangentChartOrientation4.IntegralTangentChartCalibration4 o u) :
    Donaldson.IsFundamentalClass4 u ↔
      (Nonempty M → Function.Bijective (fun z : ℤ => z • integralModelSimplex 3)) := by
  have hball := (IntegralTangentChartOrientation4.integralOrientedBallCalibration4_iff_tangentChart o u).mpr hcal
  have hlocal := (IntegralOrientedClassExistence4.integralOrientedBallCalibration4_iff_localClass o u).mp hball
  constructor
  · intro hu ⟨x⟩
    apply (orientedModelLocalClass_generator_iff o x).mp
    rw [← hlocal x]
    exact hu x
  · intro h x
    rw [hlocal x]
    exact (orientedModelLocalClass_generator_iff o x).mpr (h ⟨x⟩)

end IndexTheory.SpinCIndex.IntegralModelGeneratorReduction
