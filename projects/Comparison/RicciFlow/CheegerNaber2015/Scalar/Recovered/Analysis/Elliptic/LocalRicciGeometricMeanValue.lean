/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciBallSobolevMeanValue
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricMoserStep

/-! Local boundedness from an explicit Sobolev inequality and the actual subsolution equation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
  Analysis Analysis.Parabolic.Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive smooth scalar subsolution has a dimension-controlled actual
pointwise mean-value bound from local Ricci geometry alone. The iteration is
inside the half-ball; no Sobolev or mean-value hypothesis is supplied. -/
theorem le_sqrt_normalized_integral_sq_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x)
 :
    let V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    ∀ x ∈ riemannianBallOf g o a, f x ≤
      ricciMoserMeanValueBound (Module.finrank ℝ E) a b κ S *
        ((∫ y in riemannianClosedBallOf g o b, f y ^ 2
          ∂riemannianVolumeMeasure I M g) / V) ^ (1 / (2 : ℝ)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  have hV : 0 < V := by
    have hh := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
    exact ENNReal.toReal_pos hh.1 hh.2
  have hb2 : b < 2 := hb.trans_lt (by norm_num)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let c : ℝ≥0 := ⟨1 / V, by positivity⟩
  let ν := c • μ
  let : ν.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul μ (c := (c : ℝ≥0∞)) (by
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt (show 0 < c from one_div_pos.mpr hV)))
  have hνint (q : M → ℝ) (T : Set M) : (∫ x in T, q x ∂ν) = (∫ x in T, q x ∂μ) / V := by
    change (∫ x, q x ∂(c • μ).restrict T) = _
    rw [Measure.restrict_smul, integral_smul_nnreal_measure]
    change (1 / V) * (∫ x in T, q x ∂μ) = _
    ring
  let n := Module.finrank ℝ E
  let r := moserUpperTimeLevel a b
  let p := parabolicMoserExponent n 2
  let A := ricciMoserStepBound n a b κ S
  let U := riemannianBallOf g o a
  let F := fun x => max (f x) 0
  let L := fun j => (∫ x in riemannianClosedBallOf g o (r j), f x ^ p j ∂μ) / V
  let X := fun j => L j ^ (1 / p j)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hU2 : U ⊆ riemannianBallOf g o 2 := riemannianBallOf_mono g o (hab.trans hb2).le
  have hUK (j : ℕ) : U ⊆ riemannianClosedBallOf g o (r j) := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal a from hx).le.trans
      (ENNReal.ofReal_le_ofReal (moserUpperTimeLevel_lt hab j).le)
  have hr2 (j : ℕ) : r j < 2 := (moserUpperTimeLevel_le hab j).trans_lt hb2
  have hKU (j : ℕ) : riemannianClosedBallOf g o (r j) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (hr2 j))
  let : IsFiniteMeasure (μ.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (hUK 0)).trans_lt (hg.closedEBall_isCompact o (r 0)).measure_lt_top⟩
  let : IsFiniteMeasure (ν.restrict U) := by
    dsimp only [ν]
    rw [Measure.restrict_smul]
    infer_instance
  have hFi (j : ℕ) : IntegrableOn (fun x => f x ^ p j) (riemannianClosedBallOf g o (r j)) μ :=
    integrableOn_closedBall_rpow_of_local_positive g hg (by omega) o (hr2 j) hf hpos (p j)
  have hL0 (j : ℕ) : 0 ≤ L j := by
    apply div_nonneg _ hV.le
    apply setIntegral_nonneg (hg.closedEBall_isCompact o (r j)).measurableSet
    intro x hx
    exact Real.rpow_nonneg (hpos x (hKU j hx)).le _
  have hFf (x : M) (hx : x ∈ U) : F x = f x := max_eq_left (hpos x (hU2 hx)).le
  have hFpow (j : ℕ) : Integrable (fun x => F x ^ p j) (ν.restrict U) := by
    dsimp only [ν]
    rw [Measure.restrict_smul]
    apply Integrable.smul_measure_nnreal
    apply ((hFi j).mono_set (hUK j)).congr_fun _ hU.measurableSet
    intro x hx
    change f x ^ p j = F x ^ p j
    rw [hFf x hx]
  have hA : 1 ≤ A := le_max_left _ _
  have hroot (j : ℕ) : (∫ x, F x ^ p j ∂ν.restrict U) ^ (1 / p j) ≤ X j := by
    have he : (∫ x in U, F x ^ p j ∂μ) = ∫ x in U, f x ^ p j ∂μ := by
      apply setIntegral_congr_fun hU.measurableSet
      intro x hx
      change F x ^ p j = f x ^ p j
      rw [hFf x hx]
    rw [hνint, he]
    apply Real.rpow_le_rpow
      (div_nonneg
        (setIntegral_nonneg hU.measurableSet (fun x hx =>
          Real.rpow_nonneg (hpos x (hU2 hx)).le _)) hV.le)
      _ (div_nonneg zero_le_one (parabolicMoserExponent_pos n (by norm_num) j).le)
    apply div_le_div_of_nonneg_right _ hV.le
    apply setIntegral_mono_set (hFi j) _ (Eventually.of_forall (hUK j))
    filter_upwards [ae_restrict_mem (hg.closedEBall_isCompact o (r j)).measurableSet] with x hx
    exact Real.rpow_nonneg (hpos x (hKU j hx)).le _
  have hstep (j : ℕ) : X (j + 1) ≤
      Real.exp (moserIterationCost (parabolicMoserDecay n) (Real.log A / 2)
        (Real.log 16 / 2) j) * X j := by
    have hh := closedBall_geometric_normalized_moser_power_step g hg hn o
      ha hab hb hκ hRic hf hpos hsub j
    have hs := normalized_moser_step n (p₀ := 2) (C := 1) (A := A)
      (by norm_num) le_rfl hA (hL0 j) (hL0 (j + 1)) j (by simpa only [one_mul] using hh)
    simpa only [Real.log_one, mul_zero, zero_add] using hs
  have hbound := local_boundedness_on_open_of_moser_iteration (n := n) (μ := ν)
    (U := U) (f := F) (X := X) hU (by norm_num : (0 : ℝ) < 2)
    (fun x hx => ((hf.continuousOn.mono hU2) x hx).max continuousWithinAt_const)
    (fun x => le_max_right _ _)
    hFpow (Real.rpow_nonneg (hL0 0) _) (parabolicMoserDecay_pos n).le
    (parabolicMoserDecay_lt_one n) (div_nonneg (Real.log_nonneg hA) (by norm_num))
    (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)) (by norm_num)) hroot hstep
  dsimp only
  intro x hx
  have hh := hbound x hx
  rw [hFf x hx, tsum_moserIterationCost (parabolicMoserDecay_pos n).le
    (parabolicMoserDecay_lt_one n)] at hh
  simpa only [X, L, r, p, moserUpperTimeLevel_zero, parabolicMoserExponent_zero,
    Real.rpow_two, ricciMoserMeanValueBound] using hh
end DifferentialGeometry
