import IndexTheory.Index.ActualCoulombZeroChart4
import IndexTheory.Index.CovectorCrossCoverCoordinates4
import IndexTheory.Index.OrderedWordNorm
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.CovectorOriginalChartJets4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
  CovectorChartZeroExtension4 CovectorCoordinateNorm4 ScalarFrameVector4 MetricCovectorFiniteFrame4
  Spin4.VariationWeitzenbock4 HermitianSectionChartL2 OrderedWordNorm
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- The previously estimated real chart is exactly the real part of the
original complex metric-cotangent chart, including its zero extension. -/
theorem chart_real_part (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : E) :
    realPart (chartCoordinatesLinear I a b ρ (Q.fromRealForm α) y) =
      chartZeroVector Q a b ρ hb α y := by
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · change realPart (pushed I a _ y)=pushed I a _ y
    rw [pushed_apply_of_mem I a _ hy,pushed_apply_of_mem I a _ hy]
    ext j
    rw [coefficientVector,scalarVector_apply]
    rfl
  · change realPart (pushed I a _ y)=pushed I a _ y
    rw [pushed_apply_of_notMem I a _ hy,pushed_apply_of_notMem I a _ hy]
    rfl

/-- The imaginary part of every ORIGINAL chart of a real covector vanishes. -/
theorem chart_imag_part (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : E) :
    imagPart (chartCoordinatesLinear I a b ρ (Q.fromRealForm α) y) = 0 := by
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · change imagPart (pushed I a _ y)=0
    rw [pushed_apply_of_mem I a _ hy]
    let x := (extChartAt I a).symm (toEuclidean.symm y)
    change imagPart (ρ x • (trivializationAt C4 Q.complexCore.Fiber b).linearMapAt ℂ x (Q.fromRealForm α x))=0
    by_cases hx : ρ x=0
    · rw [hx,zero_smul];rfl
    have hxb := hb (subset_tsupport (ρ : M → ℝ) hx)
    rw [(trivializationAt C4 Q.complexCore.Fiber b).coe_linearMapAt_of_mem (R := ℂ) hxb]
    ext j
    change ((ρ x • (Q.complexCore.localTriv (Q.indexAt b) ⟨x,Q.fromRealForm α x⟩).2).ofLp j).im = 0
    simp only [PiLp.smul_apply,Complex.real_smul,Q.localTriv_fromRealForm,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero]
  · change imagPart (pushed I a _ y)=0
    rw [pushed_apply_of_notMem I a _ hy]
    rfl

variable [CompactSpace M] [I.Boundaryless]
/-- The actual original complex chart's first jet is controlled by the real
weak coordinate norms already estimated on the same real covector. -/
theorem original_chart_jet_le (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    orderedJetNorm 1 (chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) ≤
      ∑ r : Fin 4, iteratedWeakSobolevNorm 1 2 (fun y => chartZeroVector Q a b ρ hb α y r) univ := by
  have hre (r : Fin 4) : (fun y => (chartCoordinatesLinear I a b ρ (Q.fromRealForm α) y r).re) =
      fun y => chartZeroVector Q a b ρ hb α y r :=
    funext (fun y => congrArg (fun v : R4 => v r) (chart_real_part Q a b ρ hb α y))
  have him (r : Fin 4) : (fun y => (chartCoordinatesLinear I a b ρ (Q.fromRealForm α) y r).im) =
      fun _ : E => (0:ℝ) :=
    funext (fun y => congrArg (fun v : R4 => v r) (chart_imag_part Q a b ρ hb α y))
  have h := orderedJetNorm_le_weakSobolev_components 1
    (chartCoordinates_contDiff I a b ρ.contMDiff ha hb (Q.fromRealForm α))
    (chartCoordinates_hasCompactSupport I a b ha (Q.fromRealForm α))
  simpa only [hre,him,wkpNorm_zero_fun_zero (by norm_num : (1:ℝ≥0∞)≤2) isOpen_univ,
    Finset.sum_const_zero,add_zero] using h

end IndexTheory.Index.CovectorOriginalChartJets4
#print axioms IndexTheory.Index.CovectorOriginalChartJets4.original_chart_jet_le
#lint- only unusedArguments simpNF synTaut
