/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SquaredSegmentAverage
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.NestedSegmentAverage

/-! Selecting actual triples from direct and nested segment averages.
This is a zero-model prerequisite for the comparison in CC96 (2.67)--(2.79). -/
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

/-- A small actual segment-energy mass selects three prescribed endpoints
with simultaneously small direct and nested squared-segment errors. The
nested error is weighted by the actual comparison-segment length. No selected
geodesic or almost-product structure is supplied as a hypothesis. -/
theorem exists_minJoin_triple_with_small_combined_segment_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B C : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : C ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) {η : ℝ≥0∞}
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
      K r * (μ B + μ C) *
        (μ A * ENNReal.ofReal (2 * r) + ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D)) *
          (∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}, e z ∂μ) <
            η * (μ A * (μ B * μ C))) :
    ∃ x ∈ A, ∃ p ∈ B, ∃ z ∈ C,
      riemannianEDist I p z ^ 2 * (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm p z t)) +
        riemannianEDist I p z * (∫⁻ t in Icc (0 : ℝ) 1,
          riemannianEDist I x (minJoin g hEnorm p z t) ^ 2 *
            (∫⁻ s in Icc (0 : ℝ) 1, e (minJoin g hEnorm x (minJoin g hEnorm p z t) s))) < η := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
  let W := {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
  let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
  obtain ⟨F, hF, hmajor, hae, hnested⟩ :=
    exists_squared_segment_majorant_with_nested_average_bound g hEnorm hn o hq hr
      hA hB hC hAsub hBsub hCsub hRic e he
  let eA := fun z => ∫⁻ x in A, F (x, z) ∂μ
  let Z := fun pz : M × M => μ A * F pz + riemannianEDist I pz.1 pz.2 *
    (∫⁻ t in Icc (0 : ℝ) 1, eA (minJoin g hEnorm pz.1 pz.2 t))
  have hRic3 : ricciBoundedBelowOn g D
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro y hy
    exact hRic y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hmass : (∫⁻ y in D, e y ∂μ) ≤ ∫⁻ y in W, e y ∂μ := by
    apply lintegral_mono_set
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hfirst : (∫⁻ pz in B ×ˢ C, F pz ∂μ.prod μ) ≤
      ENNReal.ofReal (2 * r) * K r * (μ B + μ C) * ∫⁻ y in W, e y ∂μ := by
    calc
      _ = ∫⁻ pz in B ×ˢ C, riemannianEDist I pz.1 pz.2 ^ 2 *
          (∫⁻ t in Icc (0 : ℝ) 1, e (minJoin g hEnorm pz.1 pz.2 t)) ∂μ.prod μ :=
        lintegral_congr_ae hae.symm.restrict
      _ ≤ _ := lintegral_squared_minJoin_le_of_subsets_ball g hEnorm hn o hq hr
        hB hC hBsub hCsub hRic3 e he
      _ ≤ _ := (mul_le_mul' le_rfl hmass).trans_eq (by dsimp only [K]; ring)
  have hZ : (∫⁻ pz in B ×ˢ C, Z pz ∂μ.prod μ) < (η * μ A) * (μ B * μ C) := by
    calc
      _ = μ A * (∫⁻ pz in B ×ˢ C, F pz ∂μ.prod μ) +
          ∫⁻ pz in B ×ˢ C, riemannianEDist I pz.1 pz.2 *
            (∫⁻ t in Icc (0 : ℝ) 1, eA (minJoin g hEnorm pz.1 pz.2 t)) ∂μ.prod μ := by
        have hAF : AEMeasurable (fun pz : M × M => μ A * F pz)
            ((μ.prod μ).restrict (B ×ˢ C)) := (measurable_const.mul hF).aemeasurable
        dsimp only [Z]
        rw [lintegral_add_left' hAF, lintegral_const_mul'' _ hF.aemeasurable.restrict]
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl hfirst) hnested
      _ < _ := by
        convert hsmall using 1 <;> dsimp only [μ, D, W, K] <;> ring
  have hpz : ∃ pz ∈ B ×ˢ C, Z pz < η * μ A := by
    by_contra hnone
    push Not at hnone
    have hle : (η * μ A) * (μ B * μ C) ≤ ∫⁻ pz in B ×ˢ C, Z pz ∂μ.prod μ := by
      calc
        _ = ∫⁻ _pz in B ×ˢ C, η * μ A ∂μ.prod μ := by
          rw [setLIntegral_const, Measure.prod_prod]
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hB.prod hC)] with pz hpz
          exact hnone pz hpz
    exact (not_lt_of_ge hle) hZ
  obtain ⟨⟨p, z⟩, hpz, hZpz⟩ := hpz
  let σ := minJoin g hEnorm p z
  have hσ : Measurable σ := (minJoin_cont g hEnorm p z).measurable
  have hxt : Measurable (fun xt : M × ℝ => F (xt.1, σ xt.2)) :=
    hF.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  have hswap : (∫⁻ x in A, (∫⁻ t in Icc (0 : ℝ) 1, F (x, σ t)) ∂μ) =
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x in A, F (x, σ t) ∂μ :=
    lintegral_lintegral_swap hxt.aemeasurable
  have hid : (∫⁻ x in A, F (p, z) + riemannianEDist I p z *
      (∫⁻ t in Icc (0 : ℝ) 1, F (x, σ t)) ∂μ) = Z (p, z) := by
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul' _ _ (riemannianEDist_ne_top (I := I) p z), hswap]
    dsimp only [Z, eA, σ]
    rw [mul_comm (F (p, z)) (μ A)]
  have hx : ∃ x ∈ A, F (p, z) + riemannianEDist I p z *
      (∫⁻ t in Icc (0 : ℝ) 1, F (x, σ t)) < η := by
    by_contra hnone
    push Not at hnone
    have hle : η * μ A ≤ ∫⁻ x in A, F (p, z) + riemannianEDist I p z *
        (∫⁻ t in Icc (0 : ℝ) 1, F (x, σ t)) ∂μ := by
      calc
        _ = ∫⁻ _x in A, η ∂μ := (setLIntegral_const _ _).symm
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          exact hnone x hx
    rw [hid] at hle
    exact (not_lt_of_ge hle) hZpz
  obtain ⟨x, hxA, hx⟩ := hx
  refine ⟨x, hxA, p, hpz.1, z, hpz.2, lt_of_le_of_lt ?_ hx⟩
  exact add_le_add (hmajor (p, z))
    (mul_le_mul' le_rfl (lintegral_mono (fun t => hmajor (x, σ t))))

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
