/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SegmentInequality
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SquaredSegmentMajorant

/-! Actual two-endpoint minimizing-segment inequalities.
Source: Cheeger--Colding 1996, Theorem 2.11, printed pp. 198--200.
The local ball version has an explicit constant and a triple-ball Ricci domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Geometry.Riemannian.NormalCoordinates Integral.Measure

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise majorant for actual squared-distance segment integrals has
controlled nested averages over a second actual minimizing segment. Two local
segment inequalities use Ricci control on the ninefold ball. The majorant is
constructed, not postulated; its product-volume a.e. values are the actual
segment integrals. -/
theorem exists_squared_segment_majorant_with_nested_average_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B C : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : C ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    let μ := riemannianVolumeMeasure I M g
    let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
    let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
    ∃ F : M × M → ℝ≥0∞, Measurable F ∧
      (∀ xy, riemannianEDist I xy.1 xy.2 ^ 2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t)) ≤ F xy) ∧
      (fun xy => riemannianEDist I xy.1 xy.2 ^ 2 *
        (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))) =ᵐ[μ.prod μ] F ∧
      (∫⁻ pq in B ×ˢ C, riemannianEDist I pq.1 pq.2 *
        (∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x in A,
          F (x, minJoin g hEnorm pq.1 pq.2 t) ∂μ) ∂μ.prod μ) ≤
        K r * (μ B + μ C) *
          (ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D) *
            ∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}, e z ∂μ) := by
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
  let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
  obtain ⟨F, hF, hmajor, hae⟩ := exists_measurable_squared_minJoin_integral_majorant g hEnorm e he
  refine ⟨F, hF, hmajor, hae, ?_⟩
  let eA := fun z => ∫⁻ x in A, F (x, z) ∂μ
  have heA : Measurable eA := hF.lintegral_prod_left'
  have hD : MeasurableSet D :=
    (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
      (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
  have hAr : A ⊆ D := fun y hy =>
    (hAsub hy).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hRic3 : ricciBoundedBelowOn g D
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro y hy
    exact hRic y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have houter := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hB hC
    hBsub hCsub hRic3 eA heA
  have hsix : 2 * (3 * r) = 6 * r := by ring
  have hnine : 3 * (3 * r) = 9 * r := by ring
  have hinner := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq
    (show 0 < 3 * r by positivity) hA hD hAr (fun _ hy => hy)
    (by simpa only [hnine] using hRic) e he
  have hmass : (∫⁻ z in D, eA z ∂μ) ≤
      ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D) *
        ∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}, e z ∂μ := by
    calc
      _ = ∫⁻ xy in A ×ˢ D, F xy ∂μ.prod μ :=
        (setLIntegral_prod_symm F hF.aemeasurable.restrict).symm
      _ = ∫⁻ xy in A ×ˢ D, riemannianEDist I xy.1 xy.2 ^ 2 *
          (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t)) ∂μ.prod μ :=
        lintegral_congr_ae hae.symm.restrict
      _ ≤ ∫⁻ xy in A ×ˢ D, ENNReal.ofReal (6 * r) * (riemannianEDist I xy.1 xy.2 *
          (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t))) ∂μ.prod μ := by
        apply setLIntegral_mono' (hA.prod hD)
        intro xy hxy
        have hd : riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (6 * r) := by
          calc
            _ ≤ riemannianEDist I xy.1 o + riemannianEDist I o xy.2 := riemannianEDist_triangle
            _ ≤ ENNReal.ofReal (3 * r) + ENNReal.ofReal (3 * r) :=
              add_le_add (by rw [riemannianEDist_comm]; exact (hAr hxy.1).le) hxy.2.le
            _ = _ := by
              rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3 * r) (by positivity : 0 ≤ 3 * r)]
              congr 1
              ring
        rw [pow_two, mul_assoc]
        exact mul_le_mul' hd le_rfl
      _ = ENNReal.ofReal (6 * r) * ∫⁻ xy in A ×ˢ D, riemannianEDist I xy.1 xy.2 *
          (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm xy.1 xy.2 t)) ∂μ.prod μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        have hh := mul_le_mul' (le_rfl : ENNReal.ofReal (6 * r) ≤ ENNReal.ofReal (6 * r)) hinner
        simpa only [K, hsix, hnine, mul_assoc] using hh
  exact houter.trans (mul_le_mul' le_rfl hmass)

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
