import Continuation.SignatureTangentOrientation.LocalFamily
import Continuation.SignatureTangentOrientation.Anchor

/-! The original tangent orientation selects a unique compatible integral fundamental class. -/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open LocalHomologyTransition IntegralEuclideanModelSimplex IntegralPositiveFundamentalClass4

open Classical in
private theorem existsUnique_class_chartCoordinates
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
    (d : ℕ) (hd : Module.finrank ℝ E = d) (o : ManifoldOrientation 𝓘(ℝ, E) M d)
    (refOrientation : Orientation ℝ E (Fin d)) (c : integralLocalHomology d (0 : E)) :
    ∃! a : integralSingularHomology d M, ∀ (p x : M) (hx : x ∈ (chartAt E p).source),
      (normalizedLocalHomologyIso d (chartAt E p) x hx).hom.hom
          (integralAbsoluteToRelative d ({x}ᶜ : Set M) a) =
        if o.inChart p x (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) =
          refOrientation
        then c else -c := by
  subst d
  obtain ⟨μ, ⟨hcoords, hlocal⟩, _⟩ :=
    exists_locally_realized_family_of_tangent_orientation_locality
      o.orientation refOrientation c (by
      intro p
      have hp : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E p
      obtain ⟨U, hU, hpU, hsub, h⟩ := o.locally_constant p p hp
      exact ⟨U, by simpa only [TangentBundle.trivializationAt_baseSet] using hsub,
        hU, hpU, h⟩)
  obtain ⟨a, ha, hunique⟩ :=
    exists_unique_absolute_class_of_locally_realized_family (E := E) _ le_rfl μ hlocal
  refine ⟨a, fun p x hx => ?_, fun b hb => hunique b (fun x => ?_)⟩
  · rw [ha x]
    exact hcoords p x hx
  · let N := (normalizedLocalHomologyIso (Module.finrank ℝ E)
      (chartAt E x) x (mem_chart_source E x)).toLinearEquiv
    apply N.injective
    exact (hb x x (mem_chart_source E x)).trans (hcoords x x (mem_chart_source E x)).symm

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [CompactSpace M]

/-- For every smooth metric-independent tangent orientation there is exactly one integral
class with the prescribed sign in all original tangent charts. -/
theorem existsUnique_integralTangentChartCalibration4 (o : ManifoldOrientation I₄ M 4) :
    ∃! u : integralSingularHomology 4 M, IntegralTangentChartCalibration4 o u := by
  exact existsUnique_class_chartCoordinates 4 (by simp) o
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (integralEuclideanModelSimplex 3)

omit [CompactSpace M] in
/-- The signed chart condition implies primitivity of the local restriction at every point. -/
theorem isFundamentalClass4_of_signedCharts (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (h : IntegralTangentChartCalibration4 o u) :
    IsFundamentalClass4 u := by
  intro x
  let N := (normalizedLocalHomologyIso 4 (chartAt E₄ x) x (mem_chart_source E₄ x)).toLinearEquiv
  let z := integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u
  have he : N z = signedChartGenerator o x x (mem_chart_source E₄ x) :=
    h x x (mem_chart_source E₄ x)
  apply (Function.Bijective.of_comp_iff' N.bijective (fun k : ℤ => k • z)).mp
  simpa only [Function.comp_def, map_zsmul, he] using
    (signedChartGenerator_primitive o x x (mem_chart_source E₄ x))

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
