/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted), adapting Peng Lu's (Codex-assisted) local Sobolev
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.StandardScale

/-!
# Local Sobolev inequalities from a compact closed ball

Peng Lu's local Sobolev producers `RicciFlow.Analysis.Sobolev.complete_local_sobolev_smooth` and
`RicciFlow.Analysis.Sobolev.local_sobolev_standard_scale` assume that the metric is complete.
Their proofs use completeness only through compactness of closed metric balls and the finiteness
of ball volumes. This file replaces completeness by compactness of a single closed ball
(adaptation A1 of
the project notes); the proofs
are those of the originals with that one change.

* `local_sobolev_smooth_of_isCompact`: `complete_local_sobolev_smooth` with
  `IsCompact (riemannianClosedBallOf g o (2 * r))` in place of completeness.
* `local_sobolev_standard_scale_of_isCompact`: `local_sobolev_standard_scale` with
  `IsCompact (riemannianClosedBallOf g o (4 * r))` in place of completeness.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Local Sobolev from a compact closed ball.** The local Sobolev inequality for smooth
compactly supported tests in `B_g(o, r)`, using Ricci only on `B_g(o, 2r)`, when the closed ball
`B̄_g(o, 2r)` is compact. This is `complete_local_sobolev_smooth` with completeness of `g`
replaced by that compactness, which is all its proof uses. -/
theorem local_sobolev_smooth_of_isCompact
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 < r) (o : M) (hK : IsCompact (riemannianClosedBallOf g o (2 * r)))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (d : ℕ) (hd : 2 < d) (hnd : Module.finrank ℝ E ≤ d) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ riemannianBallOf g o r) :
    (∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure I M g) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  obtain ⟨N, tN, cN, mN, hTN, hCN, G, j, hj, hinj, hcontract,
    U, V, c, hKU, Φ, hgraph, hmetric⟩ :=
    exists_closed_metric_neighborhood g hK e
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; omega⟩
  have ho : o ∈ U := hKU (by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal (2 * r)
    rw [riemannianEDistOf_self]
    exact bot_le)
  let p : U := ⟨o, ho⟩
  have hball {ρ : ℝ} (hρ : ρ ≤ 2 * r) : riemannianBallOf g o ρ ⊆ U := by
    intro x hx
    exact hKU (hx.le.trans (ENNReal.ofReal_le_ofReal hρ))
  have hballs {ρ : ℝ} (hρ : ρ ≤ 2 * r) :=
    riemannianBallOf_eq_core_image_of_product_sheet g G U V Φ hmetric hj hinj c
      hgraph hcontract p (hball hρ)
  have hRicG := ricci_lower_on_core_ball g G U V Φ hmetric p (hballs le_rfl) hRic
  have hvol := volume_riemannianBallOf_eq_of_product_sheet g G U V Φ hmetric hj hinj c
    hgraph hcontract p (hball (by linarith : r ≤ 2 * r))
  have hreal := congrArg ENNReal.toReal hvol
  change (riemannianVolumeMeasure J N G).real (riemannianBallOf G (Φ p).val r) =
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) at hreal
  have hq : 0 < 2 * (d : ℝ) / (d - 2) := by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hcap : ∀ v : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
      tsupport v ⊆ riemannianBallOf G (Φ p).val r →
      (∫ x, |v x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure J N G) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, G.inner x (gradientFun G v x) (gradientFun G v x)
          ∂riemannianVolumeMeasure J N G) +
          (r⁻¹) ^ 2 * ∫ x, v x ^ 2 ∂riemannianVolumeMeasure J N G) := by
    intro v hv _ hvs
    have hh := closed_local_sobolev G (by rwa [hdim]) hκ hr (Φ p).val hRicG d hd
      (by rwa [hdim]) (chart_locallyLipschitz_of_contMDiff hv)
      ((subset_tsupport v).trans hvs)
    rw [hdim, hreal] at hh
    exact hh
  have hinverse := Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric
  have hback (x : U) (hx : x.val ∈ riemannianBallOf g o r) :
      (Φ.symm.symm x).val ∈ riemannianBallOf G (Φ p).val r := by
    rw [hballs (by linarith : r ≤ 2 * r)]
    exact ⟨x, hx, rfl⟩
  exact sobolev_inequality_on_core_image G g V U Φ.symm hinverse
    (hball (by linarith : r ≤ 2 * r)) hback hq hcap f hf hfc hfs

/-- **Standard-scale local Sobolev from a compact closed ball.** The local Sobolev inequality
in the normalization of Moser iteration (tests on `B_g(o, 2r)`, denominator `Vol B_g(o, r)`,
coefficient `uniformLocalSobolevCoefficient n (κ H₀)` uniform for `r² ≤ H₀`), using Ricci only on
`B_g(o, 4r)`, when the closed ball `B̄_g(o, 4r)` is compact. This is
`local_sobolev_standard_scale` with completeness of `g` replaced by that compactness, which is
all its proof uses. -/
theorem local_sobolev_standard_scale_of_isCompact
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E) {κ r H₀ : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (o : M)
    (hK : IsCompact (riemannianClosedBallOf g o (4 * r)))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * r)) (-κ))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ riemannianBallOf g o (2 * r)) :
    let ν : ℝ := localSobolevDimension (Module.finrank ℝ E)
    (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M g) ^ ((ν - 2) / ν) ≤
      (uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * H₀) * r ^ 2 /
        ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^ (2 / ν)) *
        ((∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  dsimp only
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let d := localSobolevDimension (Module.finrank ℝ E)
  let C := coarseLocalSobolevConstant (Module.finrank ℝ E)
  have hC : 0 < C := coarseLocalSobolevConstant_pos _
  have hd := localSobolevDimension_bounds hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsub {ρ : ℝ} (hρ : ρ ≤ 4 * r) : IsCompact (riemannianClosedBallOf g o ρ) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf g o ρ)
      (riemannianClosedBallOf_mono g o hρ)
  have hs := local_sobolev_smooth_of_isCompact g hn hκ (by positivity : 0 < 2 * r) o
    (hsub (by linarith)) (by simpa only [show 2 * (2 * r) = 4 * r by ring] using hRic)
    d hd.1 hd.2 hf hfc hfs
  have hV : 0 < μ.real (riemannianBallOf g o r) :=
    RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
      g o hr le_rfl (hsub (by linarith))
  have hfin : μ (riemannianBallOf g o (2 * r)) ≠ ⊤ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    apply ne_top_of_le_ne_top ((hsub (by linarith : 2 * r ≤ 4 * r)).measure_lt_top
      (μ := riemannianVolumeMeasure (I := I) (M := M) g) |>.ne)
    apply measure_mono
    intro x hx
    change riemannianEDistOf g o x ≤ ENNReal.ofReal (2 * r)
    exact le_of_lt hx
  have hvol : μ.real (riemannianBallOf g o r) ≤ μ.real (riemannianBallOf g o (2 * r)) :=
    ENNReal.toReal_mono hfin
      (measure_mono (riemannianBallOf_mono g o (by linarith : r ≤ 2 * r)))
  have hpow := Real.rpow_le_rpow hV.le hvol (by positivity : 0 ≤ 2 / (d : ℝ))
  have hkr : Real.sqrt κ * r ≤ Real.sqrt (κ * H₀) := by
    calc
      _ = Real.sqrt (κ * r ^ 2) := by rw [Real.sqrt_mul hκ, Real.sqrt_sq hr.le]
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hscale hκ)
  have hexp : Real.exp (C * Real.sqrt κ * (2 * r)) ≤
      Real.exp (2 * C * Real.sqrt (κ * H₀)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hkr hC.le]
  have hcoef : C * Real.exp (C * Real.sqrt κ * (2 * r)) * (2 * r) ^ 2 /
      μ.real (riemannianBallOf g o (2 * r)) ^ (2 / (d : ℝ)) ≤
      uniformLocalSobolevCoefficient (Module.finrank ℝ E) (κ * H₀) * r ^ 2 /
        μ.real (riemannianBallOf g o r) ^ (2 / (d : ℝ)) := by
    apply (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hV _) hpow).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold uniformLocalSobolevCoefficient
    change C * Real.exp (C * Real.sqrt κ * (2 * r)) * (2 * r) ^ 2 ≤
      4 * C * Real.exp (2 * C * Real.sqrt (κ * H₀)) * r ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (sq_nonneg r))]
  have he : 0 ≤ ∫ x, normGradSqFun g f x ∂μ := integral_nonneg (normGradSqFun_nonneg g f)
  have hm : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hinv : ((2 * r)⁻¹) ^ 2 ≤ (r ^ 2)⁻¹ := by
    have hh := one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (show r ^ 2 ≤ (2 * r) ^ 2 by nlinarith [sq_nonneg r])
    simpa only [one_div, inv_pow] using hh
  have hS := uniformLocalSobolevCoefficient_pos (Module.finrank ℝ E) (κ * H₀)
  exact hs.trans (mul_le_mul hcoef
    (add_le_add_right (mul_le_mul_of_nonneg_right hinv hm) _)
    (add_nonneg he (mul_nonneg (sq_nonneg _) hm)) (by positivity))

end RicciFlow.Analysis.Sobolev
