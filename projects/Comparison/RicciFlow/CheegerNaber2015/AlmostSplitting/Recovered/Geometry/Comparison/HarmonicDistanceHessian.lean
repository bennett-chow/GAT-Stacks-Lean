/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBoundLimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.HarmonicDistanceEnergy
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.UnitGradientError
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.NormalizedDistanceGradient

/-! Interior Hessian control from the actual metric error relative to a unit gradient. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis Geometry.Operator Geometry.Connection Geometry.Riemannian
open Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_half_ball_hessian_le_unit_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R τ t : ℝ}
    (hR : 0 < R) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2))
    {b f : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R))
    (hbΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R),
      normGradSqFun g f x = 1)
    (hAi : IntegrableOn (fun x =>
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hA : (∫ x in riemannianBallOf g o R,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
      ∂riemannianVolumeMeasure I M g) ≤
        t ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g b x))
      (riemannianClosedBallOf g o (R / 2)) (riemannianVolumeMeasure I M g) ∧
    (∫ x in riemannianClosedBallOf g o (R / 2), normSq0S g x 2 (hessTensorAt g b x)
      ∂riemannianVolumeMeasure I M g) ≤
      (6 * localRicciCutoffBound (Module.finrank ℝ E) * t +
        4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ) / R ^ 2 *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let U := riemannianBallOf g o R
  let K := riemannianClosedBallOf g o ((3 : ℝ) / 2 * (R / 2))
  let A := riemannianClosedBallOf g o (R / 2)
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let C := localRicciCutoffBound (Module.finrank ℝ E)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hC : 0 < C := local_ricci_cutoff_bound_pos (by omega)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o _
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hAK : A ⊆ K := riemannianClosedBallOf_mono g o (by linarith)
  have hAmeas : MeasurableSet A := (hg.closedEBall_isCompact o _).isClosed.measurableSet
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hμ : 0 < μ.real U := ENNReal.toReal_pos hmass.1 hmass.2
  obtain ⟨hoscInt, heInt, hosc, he⟩ :=
    gradient_length_oscillation_le_unit_error g hU hμ hmass.2 hb hf hAi ht hA
  have hoscK : (∫ x in K, |normGradSqFun g b x - 1| ∂μ) ≤ 3 * t * μ.real U := by
    have hh := setIntegral_mono_set hoscInt (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hKU)
    have ht2 : t ^ 2 ≤ t := by nlinarith
    exact hh.trans (hosc.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg))
  have heK : (∫ x in K, normGradSqFun g b x ∂μ) ≤ 4 * μ.real U := by
    have hh := setIntegral_mono_set heInt (Eventually.of_forall (normGradSqFun_nonneg g b))
      (Eventually.of_forall hKU)
    have ht2 : t ^ 2 ≤ t := by nlinarith
    exact hh.trans (he.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg))
  have hRicCut : ricciBoundedBelowOn g (riemannianBallOf g o (2 * (R / 2)))
      (-m / (R / 2) ^ 2) := by
    rw [show 2 * (R / 2) = R by ring]
    apply ricciBoundedBelowOn_mono_bound (b := -m * τ / R ^ 2)
    · have heq : -m / (R / 2) ^ 2 = -(4 * m) / R ^ 2 := by ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · exact hRic
  obtain ⟨χ, hχ, _, hχs, hχb, hχone, _, hχΔ⟩ :=
    exists_smooth_cutoff_of_local_ricci_at_radius g hg hn o (half_pos hR) hRicCut
  have hκ : 0 ≤ m * τ / R ^ 2 := by positivity
  have hRicχ : ricciBoundedBelowOn g (tsupport χ) (-(m * τ / R ^ 2)) := by
    have hh := ricciBoundedBelowOn_mono (hχs.trans hKU) hRic
    simpa only [neg_mul, neg_div] using hh
  have hcut := setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff g
    hAmeas hK hU hb hχ hχs hKU (fun x => (hχb x).1) (fun x => (hχb x).2)
    hχone hκ (fun x _ => by
      have hh := hχΔ x
      rw [laplacian_levi_eq g hχ x] at hh
      exact hh) hbΔ hRicχ 1
  have hHi := integrableOn_normSq_hessTensorAt_of_contMDiffOn (μ := μ) g hU hK hKU hAK hb
  refine ⟨hHi, hcut.trans ?_⟩
  change C / (R / 2) ^ 2 / 2 * (∫ x in K, |normGradSqFun g b x - 1| ∂μ) +
    (m * τ / R ^ 2) * (∫ x in K, normGradSqFun g b x ∂μ) ≤ _
  calc
    _ ≤ C / (R / 2) ^ 2 / 2 * (3 * t * μ.real U) +
        (m * τ / R ^ 2) * (4 * μ.real U) :=
      add_le_add (mul_le_mul_of_nonneg_left hoscK (by positivity))
        (mul_le_mul_of_nonneg_left heK hκ)
    _ = _ := by ring
end DifferentialGeometry

/-! Actual half-radius volume normalization under the local Ricci hypothesis. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_error_half_ball_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R τ : ℝ} (hR : 0 < R) (hτ1 : τ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2)) :
    let μ := riemannianVolumeMeasure I M g
    let D := doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    0 < μ.real (riemannianBallOf g o (R / 2)) ∧
      μ (riemannianBallOf g o R) ≠ ⊤ ∧
      μ.real (riemannianBallOf g o R) ≤ D * μ.real (riemannianBallOf g o (R / 2)) := by
  intro μ D
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o R) (-(4 * m) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := -m * τ / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · exact hRic
  have hvol := riemannianBallOf_volume_doubling g hg o hn (by positivity : 0 ≤ 4 * m)
    (half_pos hR) (by linarith : R / 2 ≤ R) (by linarith : R ≤ 2 * (R / 2)) hRic'
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o (half_pos hR)
  have hbig := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsmall.2) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (doublingConstant_pos _ _ hn (by positivity : 0 ≤ 4 * m)).le] at hh
  exact ⟨ENNReal.toReal_pos hsmall.1 hsmall.2, hbig.2, hh⟩
end DifferentialGeometry

/-! Actual harmonic distance approximation with scale-correct interior Hessian energy. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Actual harmonic replacement of a normalized remote distance has small
uniform error, actual gradient error and scale-correct interior Hessian energy.
All constants are chosen before the manifold, metric, radius and points. -/
theorem exists_harmonic_distance_hessian_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M) (R : ℝ), 0 < R →
        let f := fun y => (riemannianEDistOf g p₁ y).toReal - (riemannianEDistOf g p₁ o).toReal
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          ((((n - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ * R →
        ∃ (F : M → ℝ) (Lf : ℝ≥0) (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
          HasCompactSupport F ∧
          (∀ x z, edist (F x) (F z) ≤ (Lf : ℝ≥0∞) * riemannianEDistOf g x z) ∧
          F =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (2 * R))] f ∧
          (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F ∧
          u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
          b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
          (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
          (∀ x ∈ riemannianBallOf g o R, |b x - f x| ≤ ε * R) ∧
          IntegrableOn (fun x =>
            g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
            (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
          (∫ x in riemannianBallOf g o R,
            g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
            ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤ ε ∧
          IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g b x))
            (riemannianClosedBallOf g o (R / 2)) (riemannianVolumeMeasure I M g) ∧
          R ^ 2 * (∫ x in riemannianClosedBallOf g o (R / 2),
            normSq0S g x 2 (hessTensorAt g b x) ∂riemannianVolumeMeasure I M g) /
              (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2)) ≤ ε := by
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let K := localRicciCutoffBound n
  let D := doublingConstant n (4 * m)
  let C := D * (6 * K + 4 * m)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : 0 < K := local_ricci_cutoff_bound_pos (by omega)
  have hD : 0 < D := doublingConstant_pos n (4 * m) hn2 (by positivity)
  have hC : 0 < C := by dsimp only [C]; positivity
  let t := min 1 (ε / (C + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε := (min_le_right _ _).trans (div_le_self hε.le (by linarith))
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hθ : 0 < t ^ 2 := sq_pos_of_pos ht
  have hθ1 : t ^ 2 ≤ 1 := ht2.trans ht1
  have hθeps : t ^ 2 ≤ ε := ht2.trans htε
  have hCt : C * t ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (min_le_right 1 (ε / (C + 1)))
    change t * (C + 1) ≤ ε at hh
    nlinarith [ht.le]
  obtain ⟨τ₀, hτ₀, L₀, hL₀, happ⟩ :=
    exists_harmonic_distance_approximation_energy_constants.{uE, uH, uM} n hn2 hθ
  let τ := min τ₀ (t ^ 2)
  let L := max L₀ 15
  have hτ : 0 < τ := lt_min hτ₀ hθ
  have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left _ _)
  have hτ₀' : τ ≤ τ₀ := min_le_left _ _
  have hτθ : τ ≤ t ^ 2 := min_le_right _ _
  have hτ1 : τ ≤ 1 := hτθ.trans hθ1
  have hτt : τ ≤ t := hτθ.trans ht2
  have hL₀' : L₀ ≤ L := le_max_left _ _
  have hL15 : 15 ≤ L := le_max_right _ _
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR f e hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o R
  let V := riemannianBallOf g o (R / 2)
  have hn' : 2 ≤ Module.finrank ℝ E := by omega
  have hRic₀ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L₀ * R))
      (m * (-τ₀) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left (neg_le_neg hτ₀') hm
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
  have hfar₁₀ : L₀ * R ≤ (riemannianEDistOf g o p₁).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₁
  have hfar₂₀ : L₀ * R ≤ (riemannianEDistOf g o p₂).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₂
  have hbase₀ : e o ≤ τ₀ * R := hbase.trans (mul_le_mul_of_nonneg_right hτ₀' hR.le)
  obtain ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, herr,
      _, _, _, _, _, _, _, hAi, hA⟩ :=
    happ E hn H I M g hg o p₁ p₂ R hR hRic₀ hfar₁₀ hfar₂₀ hbase₀
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hμU : 0 < μ.real U := ENNReal.toReal_pos hmass.1 hmass.2
  have henergy := (div_le_iff₀ hμU).mp hA
  have hUp : U ⊆ {p₁}ᶜ := by
    intro x hx
    change x ≠ p₁
    intro heq
    subst x
    have hd : (riemannianEDistOf g o p₁).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx
    nlinarith
  have hunit := ae_normalized_distance_gradient_unit g hg p₁
    ((riemannianEDistOf g p₁ o).toReal) hUp
  have hRicU : ricciBoundedBelowOn g U (-m * τ / R ^ 2) := by
    have hh := ricciBoundedBelowOn_mono (riemannianBallOf_mono g o
      (show R ≤ 2 * L * R by nlinarith)) hRic
    simpa only [mul_neg, neg_mul] using hh
  have hRicU' : ricciBoundedBelowOn g U
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * τ / R ^ 2) := by
    simpa only [hn] using hRicU
  obtain ⟨hHi, hH⟩ := harmonic_half_ball_hessian_le_unit_error g hg hn' o hR hτ.le hτ1
    ht.le ht1 hRicU' hb hbΔ hunit hAi henergy
  rw [hn] at hH
  obtain ⟨hμV, _, hvol⟩ := harmonic_error_half_ball_volume g hg hn' o hR hτ1 hRicU'
  rw [hn] at hvol
  refine ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ,
    ?_, hAi, hA.trans hθeps, hHi, ?_⟩
  · intro x hx
    exact (herr x hx).trans (mul_le_mul_of_nonneg_right hθeps hR.le)
  · apply (div_le_iff₀ hμV).mpr
    calc
      R ^ 2 * (∫ x in riemannianClosedBallOf g o (R / 2),
          normSq0S g x 2 (hessTensorAt g b x) ∂μ) ≤
          R ^ 2 * ((6 * K * t + 4 * m * τ) / R ^ 2 * μ.real U) :=
        mul_le_mul_of_nonneg_left hH (sq_nonneg R)
      _ = (6 * K * t + 4 * m * τ) * μ.real U := by field_simp
      _ ≤ (6 * K * t + 4 * m * t) * μ.real U := by
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hτt (show 0 ≤ 4 * m by positivity)]
      _ = (6 * K + 4 * m) * t * μ.real U := by ring
      _ ≤ (6 * K + 4 * m) * t * (D * μ.real V) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = C * t * μ.real V := by dsimp only [C]; ring
      _ ≤ ε * μ.real V := mul_le_mul_of_nonneg_right hCt measureReal_nonneg
end DifferentialGeometry
