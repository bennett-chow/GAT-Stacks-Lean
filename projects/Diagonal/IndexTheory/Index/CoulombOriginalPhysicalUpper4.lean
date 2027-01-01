import IndexTheory.Index.CoulombOriginalChartUpper4
import IndexTheory.Index.CoulombCutoffSupport4
import IndexTheory.Index.MetricCotangentCodifferentialH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombOriginalPhysicalUpper4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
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


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory CoulombOriginalChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- Actual Riemannian L2 norm of the original Coulomb max norm is controlled
by the original cutoff chart's defining first jets. Density comparison is
proved for the genuine Riemannian measure and requires no Sobolev premise. -/
theorem exists_original_cutoff_L2_norm_bound (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ A : ℝ, 0≤A ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      (eLpNorm (fun x => ‖coulombValue C g q hm hq Q (ρ • α) x‖)
        2 (riemannianVolumeMeasure I M g)).toReal ≤ A *
        (‖smoothChartL2 I g a b ρ.contMDiff ha hb (Q.fromRealForm α)‖ +
          ∑ k : Fin (Module.finrank ℝ R4),
            ‖HermitianSectionH1.derivativeL2Linear I a b ρ.contMDiff ha hb
              (EuclideanSpace.single k 1) (Q.fromRealForm α)‖) := by
  have hK := (isClosed_tsupport (ρ : M → ℝ)).isCompact
  obtain ⟨B,hB,hbound⟩ := exists_original_cutoff_pointwise_bound C g q hm hq Q a b ρ ha hb
  obtain ⟨D,hD,hreverse⟩ := ConnectionH1ReverseComparison4.exists_eLpNorm_le_pushed_of_continuous I g a hK ha
  refine ⟨D*B,mul_nonneg hD.le hB,?_⟩
  intro α
  let u := fun x => ‖coulombValue C g q hm hq Q (ρ • α) x‖
  let v := cutoffCoordinates I b ρ (Q.fromRealForm α)
  let w (k : Fin (Module.finrank ℝ R4)) := fun y =>
    fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) y (EuclideanSpace.single k 1)
  have hu : Continuous u := continuous_coulomb_norm C g q hm hq Q (ρ • α)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    dsimp [u]
    rw [coulomb_cutoff_eq_zero C g q hm hq Q ρ α x hn,norm_zero]
  have hpm : AEStronglyMeasurable (pushed I a u) volume :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_measurable (I := I) a hu.measurable).aestronglyMeasurable
  have hpoint : ∀ y, ‖pushed I a u y‖≤B*(‖pushed I a v y‖+∑ k,‖w k y‖) := by
    apply norm_pushed_le_of_bound a hB huK
    intro x hx
    simpa only [u,norm_norm] using hbound α x hx
  have hv := chartCoordinates_memLp I a b ρ.contMDiff ha hb (Q.fromRealForm α)
  have hw (k : Fin (Module.finrank ℝ R4)) :=
    chartCoordinates_fderiv_memLp I a b ρ.contMDiff ha hb (Q.fromRealForm α) (EuclideanSpace.single k 1)
  have hlocal := eLpNorm_le_of_norm_le_add_sum hB hpm hv hw hpoint
  have hglobal := (hreverse u hu huK).trans (mul_le_mul' le_rfl hlocal)
  have hsum : (∑ k,eLpNorm (w k) 2 volume)≠⊤ := ENNReal.sum_ne_top.mpr (fun k _ => (hw k).ne)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨hv.ne,hsum⟩))) hglobal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le,ENNReal.toReal_ofReal hB,
    ENNReal.toReal_add hv.ne hsum,ENNReal.toReal_sum (fun k _ => (hw k).ne),
    smoothChartL2,HermitianSectionH1.derivativeL2Linear,LinearMap.coe_mk,AddHom.coe_mk,
    Lp.norm_toLp,mul_assoc,HermitianSectionL2.toSection,u,v,w] using ht

/-- The original physical positive-two-form L2 norm is bounded by the genuine
native Coulomb max norm, without changing either fiber normalization. -/
theorem physical_dPlus_le_coulomb_norm (α : SmoothRealOneForm (I := I) (M := M)) :
    ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq α)‖ ≤
      (eLpNorm (fun x => ‖coulombValue C g q hm hq Q α x‖)
        2 (riemannianVolumeMeasure I M g)).toReal := by
  let μ := riemannianVolumeMeasure I M g
  let u := fun x => ‖coulombValue C g q hm hq Q α x‖
  have hu : MemLp u 2 μ :=
    (continuous_coulomb_norm C g q hm hq Q α).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdc : Continuous (fun x => ‖dPlus C g q hm hq α x‖) :=
    continuous_norm_section (dPlus C g q hm hq α).contMDiff.continuous
  have hd : AEStronglyMeasurable (fun x => ‖dPlus C g q hm hq α x‖) μ := hdc.aestronglyMeasurable
  rw [(smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I μ).norm_map,
    smoothL2_norm_eq_eLpNorm_norm (F := C6) (V := (complexCore C).Fiber) I μ]
  apply ENNReal.toReal_mono hu.ne
  apply eLpNorm_mono_real hd
  intro x
  change ‖‖dPlus C g q hm hq α x‖‖ ≤ max _ _
  rw [norm_norm]
  exact le_max_right _ _

/-- Genuine forward L2 bound for the named smooth d-plus on each original
covector chart; the constant precedes every smooth coefficient. -/
theorem exists_original_cutoff_dPlus_L2_bound (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ A : ℝ, 0≤A ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖smoothEmbedding I (riemannianVolumeMeasure I M g) (dPlus C g q hm hq (ρ • α))‖ ≤ A *
        (‖smoothChartL2 I g a b ρ.contMDiff ha hb (Q.fromRealForm α)‖ +
          ∑ k : Fin (Module.finrank ℝ R4),
            ‖HermitianSectionH1.derivativeL2Linear I a b ρ.contMDiff ha hb
              (EuclideanSpace.single k 1) (Q.fromRealForm α)‖) := by
  obtain ⟨A,hA,h⟩ := exists_original_cutoff_L2_norm_bound C g q hm hq Q a b ρ ha hb
  exact ⟨A,hA,fun α => (physical_dPlus_le_coulomb_norm C g q hm hq Q (ρ • α)).trans (h α)⟩
end IndexTheory.Index.CoulombOriginalPhysicalUpper4
#print axioms IndexTheory.Index.CoulombOriginalPhysicalUpper4.exists_original_cutoff_dPlus_L2_bound
#lint- only unusedArguments simpNF synTaut
