import IndexTheory.Index.CoulombLocalNeighborhood4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombNeighborhoodEnergy4
open DifferentialGeometry.Geometry.Connection
open ActualCoulombLocalCoercivity4 FrozenGradientComparison4
open ActualFrozenCoulomb4 LocalDirectionalCoulomb4 SplitCoulombOperator4
open CoulombCenterNormalization4 CoulombFrozenFrameAlgebra4
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4 ScalarFrameVector4
  ActualCoulombDirectionalFormula4 Spin4.ChartCoefficients4 Spin4.CutoffPrincipal4
  FirstOrderGraphMollification
open MeasureTheory
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

open CovectorChartZeroExtension4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open ActualCoulombZeroChart4
variable [CompactSpace M]
open ActualCoulombCutoffImage4 ActualCoulombCoordinateCoercivity4
variable [T2Space M]
open CoulombLocalNeighborhood4 ActualCutoffLocalEnergy4
variable [SigmaCompactSpace M]
/-- At every point, a nonempty actual neighborhood and one constant control
all genuinely supported smooth covectors in the original physical output norm.
The frame cutoff, coordinate ball, and C2 zero-extension input are constructed. -/
theorem exists_actual_neighborhood_energy (p : M) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ U ⊆ (chartAt H p).source ∧
      ∃ hUb : U ⊆ C.baseSet (C.indexAt p), ∃ B : ℝ, 0≤B ∧
        ∀ (ρ : C^∞⟮I,M;ℝ⟯) (hρU : tsupport (ρ : M → ℝ) ⊆ U)
          (α : SmoothRealOneForm (I := I) (M := M)),
        let u := chartZeroVector (spinMetricCover C q hq) p p ρ (hρU.trans hUb) α
        let K := (fun x => toEuclidean (extChartAt I p x)) '' tsupport (ρ : M → ℝ)
        (∫ y, ‖u y‖^2)+(∫ y, ∑ k, ‖fderiv ℝ u y (EuclideanSpace.single k 1)‖^2) ≤
          B*((∫ y, (K.indicator (fun z => ‖(delta0 Q (ρ • α) (chartInverse (I := I) p z),
            show C6 from dPlus C g q hm hq (ρ • α) (chartInverse (I := I) p z))‖) y)^2)+
            (∫ y, ‖u y‖^2)) := by
  obtain ⟨η,hη,hone⟩ := exists_frame_cutoff C p
  obtain ⟨r,hr,B,hB,hbound⟩ := fixed_frame_cutoff_energy C g q hm hq Q p η hη
  obtain ⟨U,hUopen,hpU,hUa,hUb,hUone,hUball⟩ := exists_subordinate_neighborhood C p η hone r hr
  refine ⟨U,hUopen,hpU,hUa,hUb,B,hB,?_⟩
  intro ρ hρU α
  exact hbound ρ (hρU.trans hUa) (hρU.trans hUb) (fun x hx => hUone x (hρU hx))
    ((Set.image_mono hρU).trans hUball) α

end IndexTheory.Index.ActualCoulombNeighborhoodEnergy4
#print axioms IndexTheory.Index.ActualCoulombNeighborhoodEnergy4.exists_actual_neighborhood_energy
#lint- only unusedArguments simpNF synTaut
