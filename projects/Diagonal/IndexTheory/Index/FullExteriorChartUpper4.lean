import IndexTheory.Index.CovectorFirstDerivativeFrame4
import IndexTheory.Index.ActualCoulombCutoffFormula4
import IndexTheory.Index.FullExteriorFrame4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.FullExteriorChartUpper4
open FullExteriorFrame4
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

variable [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The full physical exterior norm is globally continuous. -/
theorem continuous_fullExterior_norm (α : SmoothRealOneForm (I := I) (M := M)) :
    Continuous (fun x => ‖fullExteriorValue C g q hm hq α x‖) := by
  have hd : Continuous (fun x => ‖fullExterior C g q hm hq α x‖) :=
    continuous_norm_section (fullExterior C g q hm hq α).contMDiff.continuous
  exact hd

private def coefficientBound (a : M) (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    (Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) (x : M) : ℝ :=
  ∑ r : Fin 4, (‖fullExteriorValue C g q hm hq (θ r) x‖ +
    ‖Q.fromRealForm (θ r) x‖ * ∑ k : Fin 4,
      ‖toEuclidean (chartESectionRepr (I := I) a (Y k) x)‖)

omit [I.Boundaryless] [T2Space M] in
private theorem coefficientBound_continuousOn (a : M)
    (θ : Fin 4 → SmoothRealOneForm (I := I) (M := M))
    (Y : Fin 4 → ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _)) :
    ContinuousOn (coefficientBound C g q hm hq Q a θ Y) (chartAt H a).source := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro r _
  apply ContinuousAt.add
  · exact (continuous_fullExterior_norm C g q hm hq (θ r)).continuousAt
  · apply ContinuousAt.mul
    · exact (continuous_norm_section (Q.fromRealForm (θ r)).contMDiff.continuous).continuousAt
    · apply tendsto_finsetSum
      intro k _
      apply ContinuousAt.norm
      have hbase : x ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using hx
      have hy := (contMDiffAt_section_iff_chartE I a _ hbase).mp (Y k).contMDiff.contMDiffAt
      exact toEuclidean.continuous.continuousAt.comp hy.continuousAt

/-- Pointwise genuine first-order upper estimate on an ORIGINAL defining
covector chart. No H4 norm, inverse, or elliptic lower estimate is used. -/
theorem exists_original_cutoff_pointwise_bound [CompactSpace M] [SigmaCompactSpace M]
    (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ B : ℝ, 0≤B ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (x : M),
      x ∈ tsupport (ρ : M → ℝ) →
      ‖fullExteriorValue C g q hm hq (ρ • α) x‖ ≤ B *
        (‖cutoffCoordinates I b ρ (Q.fromRealForm α) x‖ +
          ∑ k : Fin (Module.finrank ℝ R4),
            ‖fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α))
              (toEuclidean (extChartAt I a x)) (EuclideanSpace.single k 1)‖) := by
  obtain ⟨η,hη,hηone⟩ := exists_outer_cutoff Q b ρ hb
  let θ := cutoffFrameForm Q b η hη
  let Y := extendedVector Q b η hη
  have hK := (isClosed_tsupport (ρ : M → ℝ)).isCompact
  obtain ⟨B,hB⟩ := hK.bddAbove_image ((coefficientBound_continuousOn C g q hm hq Q a θ Y).mono ha)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro α x hx
  let φ := cutoffCoefficient Q b ρ hb α
  let w := cutoffCoordinates I b ρ (Q.fromRealForm α) x
  let L := fderiv ℝ (chartCoordinatesLinear I a b ρ (Q.fromRealForm α)) (toEuclidean (extChartAt I a x))
  let V : ℝ := ∑ k : Fin 4, ‖toEuclidean (chartESectionRepr (I := I) a (Y k) x)‖
  let N : ℝ := ∑ k : Fin (Module.finrank ℝ R4), ‖L (EuclideanSpace.single k 1)‖
  have hV : 0≤V := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hN : 0≤N := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hφ (r : Fin 4) : ‖φ r x‖≤‖w‖ :=
    (Complex.abs_re_le_norm (w r)).trans (PiLp.norm_apply_le w r)
  have hφd (r : Fin 4) : ‖Q.fromRealForm (cutoffDifferential (φ r).contMDiff) x‖≤V*N :=
    coefficient_differential_bound Q a b ρ η hb hη α r (ha hx) (hηone x hx)
  have hsym (r : Fin 4) :
      ‖imaginaryWedge (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential (φ r).contMDiff x))
        (covectorCoordinates g x (q (C.indexAt x) x) (θ r x))‖ ≤
        ‖Q.fromRealForm (θ r) x‖ * V * N := by
    have h := imaginaryWedge_norm_le
      (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential (φ r).contMDiff x))
      (covectorCoordinates g x (q (C.indexAt x) x) (θ r x))
    rw [metric_coordinates_norm g Q,metric_coordinates_norm g Q] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (hφd r) (norm_nonneg _)).trans_eq (by ring))
  have hformula := congrArg (fun t => fullExteriorValue C g q hm hq t x)
    (cutoff_reconstruction Q b ρ η hb hη hηone α)
  rw [fullExteriorValue_finite_frame] at hformula
  have hlocal : ‖fullExteriorValue C g q hm hq (ρ • α) x‖ ≤
      coefficientBound C g q hm hq Q a θ Y x * (‖w‖+N) := by
    rw [hformula]
    calc
      _ ≤ ∑ r : Fin 4, ‖φ r x • fullExteriorValue C g q hm hq (θ r) x +
          imaginaryWedge (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential (φ r).contMDiff x))
            (covectorCoordinates g x (q (C.indexAt x) x) (θ r x))‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin 4, (‖fullExteriorValue C g q hm hq (θ r) x‖ + ‖Q.fromRealForm (θ r) x‖*V)*(‖w‖+N) := by
        apply Finset.sum_le_sum
        intro r _
        have hterm := (norm_add_le ((φ r x) • fullExteriorValue C g q hm hq (θ r) x) _).trans (add_le_add
          ((norm_smul (φ r x) (fullExteriorValue C g q hm hq (θ r) x)).le.trans (mul_le_mul_of_nonneg_right (hφ r) (norm_nonneg _))) (hsym r))
        nlinarith only [hterm,mul_nonneg (norm_nonneg (fullExteriorValue C g q hm hq (θ r) x)) hN,
          mul_nonneg (mul_nonneg (norm_nonneg (Q.fromRealForm (θ r) x)) hV) (norm_nonneg w)]
      _ = _ := by rw [← Finset.sum_mul];rfl
  exact hlocal.trans (mul_le_mul_of_nonneg_right
    ((hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)) (add_nonneg (norm_nonneg _) hN))

end IndexTheory.Index.FullExteriorChartUpper4
#print axioms IndexTheory.Index.FullExteriorChartUpper4.exists_original_cutoff_pointwise_bound
#lint- only unusedArguments simpNF synTaut
