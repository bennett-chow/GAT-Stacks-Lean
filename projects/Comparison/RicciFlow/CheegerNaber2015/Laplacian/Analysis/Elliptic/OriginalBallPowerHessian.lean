/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PowerWeightedEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HigherOrderBallVolume
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Original-ball positive-power weighted Hessian estimates with supplied cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- One positive tolerance works before the manifold and original harmonic
function, using only its original B2 squared gradient-energy error and the
supplied uniform cutoff bound. The weighted density is proved integrable. -/
theorem exists_pos_original_ball_power_weighted_hessian_lt
    {β D θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hD : 0 ≤ D) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M)
    (u : M → ℝ)
    (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (_ : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (η : C^∞⟮I, M; ℝ⟯) (_ : HasCompactSupport (η : M → ℝ))
    (_ : tsupport (η : M → ℝ) ⊆ riemannianBallOf g o 2)
    (_ : ∀ x, 0 ≤ η x) (_ : ∀ x, η x ≤ 1)
    (_ : ∀ x ∈ tsupport (η : M → ℝ), |ΔG g η x| ≤ D)
    (_ : EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o (3 / 2))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o 2, (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)),
    let H := fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)
    IntegrableOn H (riemannianBallOf g o (3 / 2)) (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o (3 / 2), H x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ := by
  let n := Module.finrank ℝ E
  let R : ℝ := ((n - 1 : ℕ) : ℝ)
  let C := hyperbolicRadialVolume 1 (n - 1) 2 / hyperbolicRadialVolume 1 (n - 1) (3 / 2)
  let Q := β * (1 - (1 - β) * ((n : ℝ) - 1)) / (n : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos (Module.finrank ℝ E))
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hQ : 0 < Q := div_pos (mul_pos hβ0 hcoef) hn
  let F : ℝ → ℝ := fun d => C / Q *
    (D * (d * (C + 1)) + (β * (R * d)) * (1 + d * (C + 1)))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hc0 : ContinuousAt F 0 := hc.continuousAt
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hc0 θ hθ
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsmall : F δ < θ := by
    have hh := hclose (x := δ) (by
      have hd : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hd)
    have hz : F 0 = 0 := by simp [F]
    rw [hz, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o u hu hharm hRic η hK hKU hη0 hη1 hΔ hηone
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hG
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let K := tsupport (η : M → ℝ)
  let A := riemannianBallOf g o (3 / 2)
  let B := riemannianBallOf g o 2
  have hU : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hAK : A ⊆ K := by
    intro x hx
    apply subset_tsupport
    change η x ≠ 0
    rw [hηone hx]
    exact one_ne_zero
  obtain ⟨_, hApos, _, hKA, hBK⟩ := higher_order_original_ball_volume_constants
    g hg o hδ1 hRic hAK hKU
  have hKpos : 0 < μ.real K := hApos.trans_le (measureReal_mono hAK hK.measure_lt_top.ne)
  let ε := δ * (C + 1)
  have hε : 0 ≤ ε := mul_nonneg hδ.le (by linarith)
  have hs : δ ^ 2 * C ≤ ε ^ 2 := by
    dsimp [ε]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sq_nonneg C)]
  have hsq : (∫ x in K, (normGradSqFun g u x - 1) ^ 2 ∂μ) ≤ ε ^ 2 * μ.real K := by
    calc
      _ ≤ ∫ x in B, (normGradSqFun g u x - 1) ^ 2 ∂μ :=
        setIntegral_mono_set hGi (Eventually.of_forall (fun _ => sq_nonneg _))
          (Eventually.of_forall hKU)
      _ ≤ δ ^ 2 * μ.real B := hG
      _ ≤ δ ^ 2 * (C * μ.real K) := mul_le_mul_of_nonneg_left hBK (sq_nonneg _)
      _ = (δ ^ 2 * C) * μ.real K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs measureReal_nonneg
  have hec : ContinuousOn (fun x => normGradSqFun g u x - 1) K :=
    ((contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU).sub continuousOn_const
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have he : (∫ x in K, |normGradSqFun g u x - 1| ∂μ) ≤ ε * μ.real K := by
    simpa only [Measure.real, Measure.restrict_apply_univ] using!
      integral_abs_le_mul_measureReal_of_integral_sq_le (μ.restrict K) _
        (hec.integrableOn_compact hK) ((hec.pow 2).integrableOn_compact hK)
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using hKpos) hε
        (by simpa only [Measure.real, Measure.restrict_apply_univ] using hsq)
  have hRic' : ricciBoundedBelowOn g B (-(R * δ)) := by
    simpa only [mul_neg] using! hRic
  have hκ : 0 ≤ R * δ := mul_nonneg hR hδ.le
  have hi := (integrableOn_power_weighted_hessian_of_contMDiffOn_harmonic
    g hU hu hharm hκ hβ0 hβ1 hcoef hRic' hK hKU).mono_set hAK
  have hb := integral_power_weighted_hessian_le_of_gradient_energy_oscillation
    g hU hu hharm hκ hβ0 hβ1 hcoef hRic' η hA.measurableSet hK hKU
      Subset.rfl hη0 hη1 (fun x hx => (hηone hx).ge) hΔ he
  let T := ∫ x in A, normSq0S g x 2 (hessTensorAt g u x) *
    Real.sqrt (normGradSqFun g u x) ^ (β - 2) ∂μ
  let J := D * ε + (β * (R * δ)) * (1 + ε)
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg hD hε)
    (mul_nonneg (mul_nonneg hβ0.le hκ) (by linarith))
  change Q * T ≤ J * μ.real K at hb
  have hb' : Q * T ≤ J * (C * μ.real A) := hb.trans (mul_le_mul_of_nonneg_left hKA hJ)
  have hmean : T / μ.real A ≤ F δ := by
    apply (div_le_iff₀ hApos).mpr
    apply (mul_le_mul_iff_right₀ hQ).mp
    have heq : Q * (F δ * μ.real A) = J * (C * μ.real A) := by
      dsimp only [F, J, ε]
      field_simp [ne_of_gt hQ]
    rw [heq]
    exact hb'
  exact ⟨hi, hmean.trans_lt hsmall⟩
end DifferentialGeometry
