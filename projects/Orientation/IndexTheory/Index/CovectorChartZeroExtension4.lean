import IndexTheory.Index.ActualCoulombChartFormula4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CovectorChartZeroExtension4
open DifferentialGeometry.Analysis.Sobolev.Chart
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  MetricCovectorFiniteFrame4 CoulombPrincipalSymbol4 ScalarFrameVector4
  ActualCoulombChartFormula4 Spin4.ChartCoefficients4
  Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- The genuine real four-vector of a cutoff covector's smooth frame coefficients. -/
def coefficientVector (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) : M → R4 :=
  scalarVector (fun j x => cutoffCoefficient Q b ρ hb α j x)

theorem coefficientVector_contMDiff (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ,R4) ∞ (coefficientVector Q b ρ hb α) := by
  unfold coefficientVector scalarVector
  apply ContMDiff.sum
  intro j _
  exact (cutoffCoefficient Q b ρ hb α j).contMDiff.smul contMDiff_const

theorem coefficientVector_eq_zero (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) (hx : ρ x=0) :
    coefficientVector Q b ρ hb α x=0 := by
  have hj (j : Fin 4) : cutoffCoefficient Q b ρ hb α j x=0 := by
    change (Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)) (ρ x • _) = 0
    rw [hx,zero_smul,map_zero]
  simp only [coefficientVector,scalarVector,hj,zero_smul,Finset.sum_const_zero]

/-- The vector's support lies in the actual defining cutoff support. -/
theorem coefficientVector_tsupport (b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    tsupport (coefficientVector Q b ρ hb α) ⊆ tsupport (ρ : M → ℝ) := by
  apply closure_mono
  intro x hx
  by_contra hn
  simp only [Function.mem_support,not_not] at hn
  exact hx (coefficientVector_eq_zero Q b ρ hb α x hn)

/-- Genuine zero extension in the existing Euclidean chart. -/
def chartZeroVector (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :=
  pushed I a (coefficientVector Q b ρ hb α)

variable [CompactSpace M] [I.Boundaryless]
/-- Smoothness and compact support of the zero extension are consequences of
actual cutoff support containment, not analytic assumptions on the chart input. -/
theorem chartZeroVector_regular (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContDiff ℝ ∞ (chartZeroVector Q a b ρ hb α) ∧
      HasCompactSupport (chartZeroVector Q a b ρ hb α) ∧
      tsupport (chartZeroVector Q a b ρ hb α) ⊆
        (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ) := by
  have hK := (isClosed_tsupport (ρ : M → ℝ)).isCompact
  have hs := coefficientVector_tsupport Q b ρ hb α
  exact ⟨contDiff_pushed I a hK ha hs (coefficientVector_contMDiff Q b ρ hb α),
    pushed_hasCompactSupport I a hK ha hs,pushed_tsupport_subset I a hK ha hs⟩

omit [CompactSpace M] in
/-- On the genuine open chart target, the compact zero extension agrees as a
function germ with the actual pulled coefficient vector. -/
theorem chartZeroVector_eventuallyEq (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))}
    (hy : y ∈ chartTargetEuclid (I := I) a) :
    chartZeroVector Q a b ρ hb α =ᶠ[𝓝 y]
      chartVector a (cutoffCoefficient Q b ρ hb α) := by
  filter_upwards [(chartTargetEuclid_isOpen (I := I) a).mem_nhds hy] with z hz
  exact pushed_apply_of_mem I a (coefficientVector Q b ρ hb α) hz

end IndexTheory.Index.CovectorChartZeroExtension4
#print axioms IndexTheory.Index.CovectorChartZeroExtension4.chartZeroVector_regular
#lint- only unusedArguments simpNF synTaut
