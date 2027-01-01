/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.ConstantPoissonKato
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricMeanValue

/-! Pointwise gradient control for actual constant-Laplacian solutions. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Geometric Moser iteration and the constant-Poisson Kato inequality control
the actual squared gradient by its integral. Positive regularization is removed;
there is no assumed gradient bound, Sobolev estimate or fourth-moment input. -/
theorem normGradSq_le_meanValue_of_constant_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = c)
    {x : M} (hx : x ∈ riemannianBallOf g o a) :
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    normGradSqFun g u x ≤
      (ricciMoserMeanValueBound (Module.finrank ℝ E) a b
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) S) ^ 2 *
        ((∫ y in riemannianClosedBallOf g o b, normGradSqFun g u y ∂μ) / V) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let K := riemannianClosedBallOf g o b
  let κ : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let S := 2 * (localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
  let C := ricciMoserMeanValueBound (Module.finrank ℝ E) a b κ S
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hV : 0 < V := by
    have hm := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1 / 2)
    exact ENNReal.toReal_pos hm.1 hm.2
  have hU : IsOpen (riemannianBallOf g o 2) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o b
  have hKU : K ⊆ riemannianBallOf g o 2 := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith))
  have hGi : IntegrableOn (normGradSqFun g u) K μ :=
    ((contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU).integrableOn_compact hK
  have hG0 : 0 ≤ ∫ y in K, normGradSqFun g u y ∂μ :=
    integral_nonneg (normGradSqFun_nonneg g u)
  have hreg (ε : ℝ) (hε : 0 < ε) :
      normGradSqFun g u x ≤ C ^ 2 *
        ((ε * μ.real K + ∫ y in K, normGradSqFun g u y ∂μ) / V) := by
    have hq := contMDiffOn_regularized_gradient_norm g hU hu hε
    have hp (y : M) (_hy : y ∈ riemannianBallOf g o 2) :
        0 < Real.sqrt (ε + normGradSqFun g u y) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u y))
    have hsub (y : M) (hy : y ∈ riemannianBallOf g o 2) :=
      laplacian_regularized_gradient_norm_ge_of_contMDiffOn_constant_laplacian
        g hU hu c hΔ (show 0 ≤ κ by positivity) hε hRic hy
    have hm := le_sqrt_normalized_integral_sq_of_local_ricci g hg hn o ha hab hb
      (show 0 ≤ κ by positivity) hRic hq hp hsub x hx
    have hεi : IntegrableOn (fun _ : M => ε) K μ :=
      continuous_const.continuousOn.integrableOn_compact hK
    have hsqint : (∫ y in K, Real.sqrt (ε + normGradSqFun g u y) ^ 2 ∂μ) =
        ε * μ.real K + ∫ y in K, normGradSqFun g u y ∂μ := by
      calc
        _ = ∫ y in K, ε + normGradSqFun g u y ∂μ := by
          apply setIntegral_congr_fun hK.measurableSet
          intro y _
          exact Real.sq_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u y))
        _ = _ := by
          rw [integral_add hεi hGi, setIntegral_const, smul_eq_mul]
          ring
    change Real.sqrt (ε + normGradSqFun g u x) ≤
      C * ((∫ y in K, Real.sqrt (ε + normGradSqFun g u y) ^ 2 ∂μ) / V) ^ (1 / (2 : ℝ)) at hm
    rw [hsqint, ← Real.sqrt_eq_rpow] at hm
    have hr0 : 0 ≤ (ε * μ.real K + ∫ y in K, normGradSqFun g u y ∂μ) / V := by positivity
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hm
    rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt hr0,
      Real.sq_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u x))] at hsq
    linarith only [hsq, hε]
  let Q := C ^ 2 * μ.real K / V
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  change normGradSqFun g u x ≤ C ^ 2 * ((∫ y in K, normGradSqFun g u y ∂μ) / V)
  apply le_of_forall_pos_le_add
  intro η hη
  have hε : 0 < η / (Q + 1) := div_pos hη (by positivity)
  have hbound := hreg (η / (Q + 1)) hε
  have hidentity : C ^ 2 *
      (((η / (Q + 1)) * μ.real K + ∫ y in K, normGradSqFun g u y ∂μ) / V) =
      C ^ 2 * ((∫ y in K, normGradSqFun g u y ∂μ) / V) + (η / (Q + 1)) * Q := by
    dsimp only [Q]
    ring
  rw [hidentity] at hbound
  have hcancel : (η / (Q + 1)) * (Q + 1) = η := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hbound, hcancel, hε]

end RicciFlow.Analysis.Elliptic
