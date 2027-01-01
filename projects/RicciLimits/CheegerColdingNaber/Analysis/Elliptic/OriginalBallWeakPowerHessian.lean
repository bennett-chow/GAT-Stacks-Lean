/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalWeakCutoffWeightedHessian
import CheegerColdingNaber.Geometry.Comparison.OriginalBallWeakCutoffData
import CheegerColdingNaber.Analysis.Elliptic.PowerWeightedEnergy
import CheegerColdingNaber.Analysis.Integration.SquareMeanAbsolute
import CheegerColdingNaber.Geometry.Comparison.HigherOrderBallVolume
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative

/-! Original-ball positive-power weighted Hessian estimates from original gradient bounds. -/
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

/-- A dimension-only positive tolerance gives the original-ball positive-power
weighted Hessian estimate from the actual gradient upper bound and squared
energy error. The weak cutoff is constructed; no cutoff is supplied. -/
theorem exists_pos_original_ball_power_weighted_hessian_lt_of_gradient_bound
    {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hθ : 0 < θ) :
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
    (_ : ∀ x ∈ riemannianBallOf g o 2, Real.sqrt (normGradSqFun g u x) ≤ 1 + δ),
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
  let D := 4 * Analysis.CutoffProfile.derivBound * (4 * R / 3 + R) +
    16 * Analysis.CutoffProfile.derivBound
  have hD : 0 ≤ D := by
    have := Analysis.CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  let F : ℝ → ℝ := fun d => C / Q *
    (D * ((1 + d) ^ β - 1 + d * (C + 1)) + (β * (R * d)) * (1 + d * (C + 1)))
  have hc : Continuous F := by
    have hp : Continuous (fun d : ℝ => (1 + d) ^ β) :=
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hβ0.le)
    dsimp only [F]
    fun_prop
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
  intro M _ _ _ _ _ _ _ g hg o u hu hharm hRic hgrad
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hG
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let K := riemannianClosedBallOf g o (15 / 8)
  let A := riemannianBallOf g o (3 / 2)
  let B := riemannianBallOf g o 2
  have hU : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o (15 / 8)
  have hKU : K ⊆ B := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hAK : A ⊆ K := by
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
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
  have hRicCut : ricciBoundedBelowOn g B
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1 : ℝ) ^ 2)) := by
    intro x hx v
    have hh := hRic' x hx v
    have hv := metric_inner_self_nonneg g x v
    have hm : R * δ ≤ R := mul_le_of_le_one_right hR hδ1
    change -(R * δ) * g.inner x v v ≤ ricciTensor g x v v at hh
    change (R * (-(1 : ℝ) ^ 2)) * g.inner x v v ≤ ricciTensor g x v v
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hm) hv]
  let χ := fun x => Analysis.CutoffProfile.value (4 * (riemannianEDistOf g o x).toReal - 5)
  obtain ⟨hχc, hχsupp, hχ01, hχone, hχlip⟩ :=
    original_ball_cutoff_compact_lipschitz g hg o
  have hχK : tsupport χ ⊆ interior K := by
    apply hχsupp.trans
    have hball : riemannianBallOf g o (15 / 8) ⊆ interior K :=
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).subset_interior_iff.mpr
        (fun x hx => (show riemannianEDistOf g o x ≤ ENNReal.ofReal (15 / 8) from hx.le))
    apply Subset.trans _ hball
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨hi, hweak⟩ := power_weighted_hessian_weak_cutoff_estimate_of_contMDiffOn
    g hU hu hA hK hAK hKU hharm hκ hβ0 hβ1 hcoef hRic'
    (L := 1 + δ) (by linarith) hD (fun x hx => hgrad x (hKU hx))
    (Λ := ⟨4 * Analysis.CutoffProfile.derivBound,
      mul_nonneg (by norm_num) Analysis.CutoffProfile.derivBound_nonneg⟩)
    (by
      intro x y
      have hh := hχlip x y
      convert hh using 1
      congr 1
      exact ENNReal.ofReal_coe_nnreal.symm)
    hχc hχK (fun x => (hχ01 x).1) (fun x => (hχ01 x).2)
    (fun x hx => hχone (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx.le))
    (fun x ψ hψ hm => by
      have hh := laplacian_upper_test_original_ball_cutoff_ge g hg o
        (by norm_num : (0 : ℝ) ≤ 1) hRicCut hψ hm
      simpa only [D, R, n, mul_one] using hh)
  let q := fun x => Real.sqrt (normGradSqFun g u x) ^ β
  have hqc : ContinuousOn q K :=
    ((contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU).sqrt.rpow_const
      (fun _ _ => Or.inr hβ0.le)
  have hpoint (x : M) : |q x - 1| ≤ |normGradSqFun g u x - 1| := by
    have hh := Real.abs_rpow_sub_one_mono_exponent
      (Real.sqrt_nonneg (normGradSqFun g u x)) hβ0.le (show β ≤ 2 by linarith)
    rw [Real.rpow_two, Real.sq_sqrt (normGradSqFun_nonneg g u x)] at hh
    exact hh
  have hqi : IntegrableOn q K μ := hqc.integrableOn_compact hK
  have hei : IntegrableOn (fun x => |normGradSqFun g u x - 1|) K μ :=
    hec.abs.integrableOn_compact hK
  have h1i : IntegrableOn (fun _ : M => (1 : ℝ)) K μ :=
    continuousOn_const.integrableOn_compact hK
  have hqbound : (∫ x in K, q x ∂μ) ≤ (1 + ε) * μ.real K := by
    calc
      _ ≤ ∫ x in K, 1 + |normGradSqFun g u x - 1| ∂μ := by
        apply integral_mono hqi (h1i.add hei)
        intro x
        change q x ≤ 1 + |normGradSqFun g u x - 1|
        linarith [le_abs_self (q x - 1), hpoint x]
      _ = μ.real K + ∫ x in K, |normGradSqFun g u x - 1| ∂μ := by
        rw [integral_add h1i hei, setIntegral_const]
        simp only [smul_eq_mul, mul_one]
      _ ≤ _ := by nlinarith only [he]
  have hdeficit : (∫ x in K, (1 + δ) ^ β - q x ∂μ) ≤
      ((1 + δ) ^ β - 1 + ε) * μ.real K := by
    have hci : IntegrableOn (fun _ : M => (1 + δ) ^ β - 1) K μ :=
      continuousOn_const.integrableOn_compact hK
    calc
      _ ≤ ∫ x in K, ((1 + δ) ^ β - 1) + |normGradSqFun g u x - 1| ∂μ := by
        apply integral_mono
          ((continuousOn_const.sub hqc).integrableOn_compact hK) (hci.add hei)
        intro x
        change (1 + δ) ^ β - q x ≤ ((1 + δ) ^ β - 1) +
          |normGradSqFun g u x - 1|
        linarith [neg_le_abs (q x - 1), hpoint x]
      _ = ((1 + δ) ^ β - 1) * μ.real K +
          ∫ x in K, |normGradSqFun g u x - 1| ∂μ := by
        rw [integral_add hci hei, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by nlinarith only [he]
  let T := ∫ x in A, normSq0S g x 2 (hessTensorAt g u x) *
    Real.sqrt (normGradSqFun g u x) ^ (β - 2) ∂μ
  let J := D * ((1 + δ) ^ β - 1 + ε) + (β * (R * δ)) * (1 + ε)
  have hpow : 1 ≤ (1 + δ) ^ β := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (show 1 ≤ 1 + δ by linarith) hβ0.le
    simpa only [Real.one_rpow] using hh
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg hD (by linarith))
    (mul_nonneg (mul_nonneg hβ0.le hκ) (by linarith))
  have hb : Q * T ≤ J * μ.real K := by
    apply hweak.trans
    have hh := add_le_add (mul_le_mul_of_nonneg_left hdeficit hD)
      (mul_le_mul_of_nonneg_left hqbound (mul_nonneg hβ0.le hκ))
    convert hh using 1
    dsimp only [J]
    ring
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
