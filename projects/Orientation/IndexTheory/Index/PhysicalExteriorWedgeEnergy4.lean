import IndexTheory.Index.TwoFormWedge4
import IndexTheory.Index.FullExteriorFrame4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalExteriorWedgeEnergy4
open MetricComplexTwoForm4 MetricTwoFormRange4
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Imaginary physical coefficients of an actual real two-form in an ordered frame. -/
def imaginaryCoordinates (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) : C6 :=
  WithLp.toLp 2 (fun p => Complex.I * ((TwoFormWedge4.coordinates (𝕜 := ℝ) θ e p : ℝ) : ℂ))

/-- The Hermitian Hodge-star energy is the actual factorial-normalized real
wedge coefficient. Both imaginary factors cancel through conjugation. -/
theorem inner_star_eq_wedge (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    (inner ℂ (imaginaryCoordinates θ e) (starOperator (imaginaryCoordinates θ e))).re =
      ContinuousAlternatingMap.wedgeProduct θ θ (ContinuousLinearMap.mul ℝ ℝ) e := by
  rw [TwoFormWedge4.wedge_apply]
  simp [PiLp.inner_apply,imaginaryCoordinates,starOperator_apply,
    TwoFormWedge4.coordinates,TwoFormRepresentation4.pairFirst,
    TwoFormRepresentation4.pairSecond,Fin.sum_univ_succ]
  ring

open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The actual six physical exterior coefficients, in the selected spin frame. -/
theorem fullExteriorValue_eq_imaginaryCoordinates
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    fullExteriorValue C g q hm hq α x =
      imaginaryCoordinates (realExterior α x)
        (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single i 1)) := by
  change tangentCoordinatesEquiv g x (q (C.indexAt x) x) (imaginaryExterior α x) = _
  rw [tangentCoordinatesEquiv_apply]
  ext p
  exact imaginaryExterior_apply α x _

/-- Pointwise physical energy is the actual exterior square, with the original
normalization, orientation, actual exterior derivative and frame retained. -/
theorem fullExterior_star_energy_eq_wedge
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (inner ℂ (fullExteriorValue C g q hm hq α x)
      (starOperator (fullExteriorValue C g q hm hq α x))).re =
      ContinuousAlternatingMap.wedgeProduct (realExterior α x) (realExterior α x)
        (ContinuousLinearMap.mul ℝ ℝ)
        (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single i 1)) := by
  rw [fullExteriorValue_eq_imaginaryCoordinates]
  exact inner_star_eq_wedge _ _
end IndexTheory.Index.PhysicalExteriorWedgeEnergy4
#print axioms IndexTheory.Index.PhysicalExteriorWedgeEnergy4.inner_star_eq_wedge
#lint- only unusedArguments simpNF synTaut
