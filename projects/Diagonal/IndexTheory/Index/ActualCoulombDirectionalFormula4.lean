import IndexTheory.Index.FixedFrameCoulomb4
import IndexTheory.Index.MetricCovectorFrameCoordinates4
import IndexTheory.Index.CoulombBilinearCoordinates4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombDirectionalFormula4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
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

/-- In the aligned geometric input frame, the original operator has the exact
constant Coulomb matrices applied to actual metric-frame scalar derivatives.
The original codifferential cover Q is retained. -/
theorem actual_directional_formula (b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (φ : Fin 4 → C^∞⟮I,M;ℝ⟯) (x : M) (hx : x ∈ C.baseSet (C.indexAt b))
    (hηx : η x=1) :
    let Qₛ := spinMetricCover C q hq
    let θ := cutoffFrameForm Qₛ b η hη
    fixedValue C g q hm hq Q (C.indexAt b) (∑ j, φ j • θ j) x =
      (∑ j, φ j x • fixedValue C g q hm hq Q (C.indexAt b) (θ j) x) +
        ∑ r, coulombSymbol (coordinateDirection r)
          (∑ j, cutoffDifferential (φ j).contMDiff x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
              (coordinateDirection r)) • coordinateDirection j) := by
  dsimp only
  rw [fixedValue_finite_frame C g q hm hq Q (C.indexAt b) φ _ x hx,
    Finset.sum_add_distrib]
  congr 1
  have hf (j : Fin 4) : covectorCoordinates g x (q (C.indexAt b) x)
      (cutoffFrameForm (spinMetricCover C q hq) b η hη j x) = coordinateDirection j := by
    simpa only [hηx,one_smul,coordinateDirection] using
      cutoffFrame_coordinates (spinMetricCover C q hq) b η hη j x
  simp_rw [hf]
  rw [symbol_matrix_sum]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [covectorCoordinates_apply]
  rfl

variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
/-- The aligned input frame and original cutoff reconstruction are constructed;
no derivative representation is a hypothesis. -/
theorem exists_actual_cutoff_directional_formula (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    let Qₛ := spinMetricCover C q hq
    ∃ η : C^∞⟮I,M;ℝ⟯, ∃ hη : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b),
      ∀ α : SmoothRealOneForm (I := I) (M := M), ∀ x ∈ tsupport (ρ : M → ℝ),
      let φ := cutoffCoefficient Qₛ b ρ hρ α
      let θ := cutoffFrameForm Qₛ b η hη
      fixedValue C g q hm hq Q (C.indexAt b) (ρ • α) x =
        (∑ j, φ j x • fixedValue C g q hm hq Q (C.indexAt b) (θ j) x) +
          ∑ r, coulombSymbol (coordinateDirection r)
            (∑ j, cutoffDifferential (φ j).contMDiff x
              (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
                (coordinateDirection r)) • coordinateDirection j) := by
  dsimp only
  obtain ⟨η,hη,hηone⟩ := exists_outer_cutoff (spinMetricCover C q hq) b ρ hρ
  refine ⟨η,hη,?_⟩
  intro α x hx
  rw [cutoff_reconstruction (spinMetricCover C q hq) b ρ η hρ hη hηone α]
  exact actual_directional_formula C g q hm hq Q b η hη
    (cutoffCoefficient (spinMetricCover C q hq) b ρ hρ α) x (hρ hx) (hηone x hx)

end IndexTheory.Index.ActualCoulombDirectionalFormula4
#print axioms IndexTheory.Index.ActualCoulombDirectionalFormula4.exists_actual_cutoff_directional_formula
#lint- only unusedArguments simpNF synTaut
