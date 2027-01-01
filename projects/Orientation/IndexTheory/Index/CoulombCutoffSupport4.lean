import IndexTheory.Index.ActualCoulombNeighborhoodEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCutoffSupport4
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
open ActualCoulombFrameFormula4
/-- Genuine locality of the original differential operator, proved by its
actual scalar Leibniz formula and the vanishing differential off cutoff support. -/
theorem coulomb_cutoff_eq_zero (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∉ tsupport (ρ : M → ℝ)) :
    coulombValue C g q hm hq Q (ρ • α) x=0 := by
  have hd : cutoffDifferential ρ.contMDiff x=0 := by
    change mvfderiv I (fun y => ρ y) x=0
    exact Spin4.WeakChartSummands4.mvfderiv_eq_zero_of_notMem_tsupport hx
  rw [coulombValue_scalar_product,image_eq_zero_of_notMem_tsupport hx,zero_smul,
    hd,covectorCoordinates_zero,←symbolFirst_apply,map_zero,add_zero]

/-- The actual fixed containing-frame output also vanishes off cutoff support. -/
theorem fixed_cutoff_eq_zero (i : ι) (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∉ tsupport (ρ : M → ℝ)) :
    fixedValue C g q hm hq Q i (ρ • α) x=0 := by
  have h := coulomb_cutoff_eq_zero C g q hm hq Q ρ α x hx
  apply Prod.ext
  · change delta0 Q (ρ • α) x = 0
    exact congrArg Prod.fst h
  · have hd : (show C6 from dPlus C g q hm hq (ρ • α) x)=0 := congrArg Prod.snd h
    change dPlus C g q hm hq (ρ • α) x=0 at hd
    change ((complexCore C).localTriv i).linearMapAt ℂ x (dPlus C g q hm hq (ρ • α) x)=0
    rw [hd,map_zero]

theorem fixed_cutoff_tsupport (i : ι) (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    tsupport (fixedValue C g q hm hq Q i (ρ • α)) ⊆ tsupport (ρ : M → ℝ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (fixed_cutoff_eq_zero C g q hm hq Q i ρ α x hn)

/-- Support containment promotes the actual local frame regularity to a
smooth global fixed-vector-valued function, even across the frame boundary. -/
theorem fixed_cutoff_contMDiff [T2Space M] (i : ι) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet i)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ,ℝ × C6) ∞ (fixedValue C g q hm hq Q i (ρ • α)) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hb := hρ (fixed_cutoff_tsupport C g q hm hq Q i ρ α hx)
  exact (fixedValue_contMDiffOn C g q hm hq Q i (ρ • α)).contMDiffAt
    ((C.isOpen_baseSet i).mem_nhds hb)

/-- The original physical max norm agrees globally, including outside the
containing frame patch where both cutoff outputs vanish. -/
theorem fixed_cutoff_norm (i : ι) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρ : tsupport (ρ : M → ℝ) ⊆ C.baseSet i)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    ‖fixedValue C g q hm hq Q i (ρ • α) x‖ =
      ‖coulombValue C g q hm hq Q (ρ • α) x‖ := by
  by_cases hx : x∈tsupport (ρ : M → ℝ)
  · exact fixedValue_norm C g q hm hq Q i (ρ • α) x (hρ hx)
  · rw [fixed_cutoff_eq_zero C g q hm hq Q i ρ α x hx,
      coulomb_cutoff_eq_zero C g q hm hq Q ρ α x hx]

end IndexTheory.Index.CoulombCutoffSupport4
#print axioms IndexTheory.Index.CoulombCutoffSupport4.fixed_cutoff_contMDiff
#lint- only unusedArguments simpNF synTaut
