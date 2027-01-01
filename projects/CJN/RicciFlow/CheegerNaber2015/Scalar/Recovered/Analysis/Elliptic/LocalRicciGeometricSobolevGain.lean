/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciBallCompactPowerTest
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciCompactSobolev

/-! One elliptic exponent-gain step from a separately stated Sobolev inequality.
The geometric Sobolev inequality itself remains an explicit input. Compare
Chow et al., MSM163, chapter25.tex, Proposition notes_and_commentary:lbl1207. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci geometry gives the actual higher-power step on every nested
pair of balls inside the half-ball, with no supplied Sobolev inequality. -/
theorem integral_closedBall_rpow_gain_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b p κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hp : 2 ≤ p) (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2))
    (hpos : ∀ x ∈ riemannianBallOf g o 2, 0 < f x)
    (hsub : ∀ x ∈ riemannianBallOf g o 2, -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    let χ : ℝ := 1 + 2 / (Module.finrank ℝ E : ℝ)
    let μ := riemannianVolumeMeasure I M g
    let V := μ.real (riemannianBallOf g o (1 / 2))
    let S := 2 * (Analysis.localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2
    IntegrableOn (fun x => f x ^ (p * χ)) (riemannianClosedBallOf g o a) μ ∧
    (∫ x in riemannianClosedBallOf g o a, f x ^ (p * χ) ∂μ) ^ (1 / χ) ≤
      (S * V ^ (1 / χ - 1)) *
        (Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + p * κ / 2 + 1) *
        ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p ∂μ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let χ : ℝ := 1 + 2 / (Module.finrank ℝ E : ℝ)
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let S := (2 * (Analysis.localRicciSobolevBound (Module.finrank ℝ E) (1 / 60)) ^ 2) *
    V ^ (1 / χ - 1)
  have hχ : 1 < χ := by
    dsimp only [χ]
    exact lt_add_of_pos_right _ (by positivity)
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  change IntegrableOn (fun x => f x ^ (p * χ)) (riemannianClosedBallOf g o a) μ ∧
    (∫ x in riemannianClosedBallOf g o a, f x ^ (p * χ) ∂μ) ^ (1 / χ) ≤
      S * (Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 + p * κ / 2 + 1) *
        ∫ x in riemannianClosedBallOf g o ((a + b) / 2), f x ^ p ∂μ
  have hχ0 : 0 < χ := by linarith
  have hKU : riemannianClosedBallOf g o ((a + b) / 2) ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
  have hAU : riemannianClosedBallOf g o a ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
  obtain ⟨ψ, hψ, hψc, hψK, _, hψeq, _, _, hmass, henergy⟩ :=
    exists_compact_power_test_of_local_ricci g hg hn o ha hab
      (hb.trans (by norm_num)) hp hκ hRic hf hpos hsub
  have hPi : Integrable (fun x => |ψ x| ^ (2 * χ)) μ :=
    (hψ.continuous.abs.rpow_const (fun _ => Or.inr (by positivity))).integrable_of_hasCompactSupport
      (hψc.comp_left (g := fun t : ℝ => |t| ^ (2 * χ))
        (show |(0 : ℝ)| ^ (2 * χ) = 0 by
        rw [abs_zero, Real.zero_rpow (by positivity : 2 * χ ≠ 0)]))
  have heq (x : M) (hx : x ∈ riemannianClosedBallOf g o a) :
      |ψ x| ^ (2 * χ) = f x ^ (p * χ) := by
    rw [hψeq hx, abs_of_nonneg (Real.rpow_nonneg (hpos x (hAU hx)).le _),
      ← Real.rpow_mul (hpos x (hAU hx)).le]
    congr 1
    ring
  have hAi : IntegrableOn (fun x => f x ^ (p * χ)) (riemannianClosedBallOf g o a) μ :=
    hPi.integrableOn.congr_fun heq (hg.closedEBall_isCompact o a).measurableSet
  refine ⟨hAi, ?_⟩
  have hAi0 : 0 ≤ ∫ x in riemannianClosedBallOf g o a, f x ^ (p * χ) ∂μ := by
    apply setIntegral_nonneg (hg.closedEBall_isCompact o a).measurableSet
    intro x hx
    exact Real.rpow_nonneg (hpos x (hAU hx)).le _
  have hinner : (∫ x in riemannianClosedBallOf g o a, f x ^ (p * χ) ∂μ) ≤
      ∫ x, |ψ x| ^ (2 * χ) ∂μ := by
    have he : (∫ x in riemannianClosedBallOf g o a, |ψ x| ^ (2 * χ) ∂μ) =
        ∫ x in riemannianClosedBallOf g o a, f x ^ (p * χ) ∂μ :=
      setIntegral_congr_fun (hg.closedEBall_isCompact o a).measurableSet heq
    rw [← he]
    exact setIntegral_le_integral hPi
      (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _))
  have hroot := Real.rpow_le_rpow hAi0 hinner (by positivity : 0 ≤ 1 / χ)
  have hKhalf : riemannianClosedBallOf g o ((a + b) / 2) ⊆
      riemannianBallOf g o (1 / 2) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith))
  have hs₀ := local_ricci_compact_Sobolev g hg hn o hRic hψ (hψK.trans hKhalf)
  have hq : 2 + 4 / (Module.finrank ℝ E : ℝ) = 2 * χ := by dsimp only [χ]; ring
  have hqi : 2 / (2 * χ) = 1 / χ := by field_simp
  have hs : (∫ x, |ψ x| ^ (2 * χ) ∂μ) ^ (1 / χ) ≤
      S * ((∫ x, normGradSqFun g ψ x ∂μ) + ∫ x, ψ x ^ 2 ∂μ) := by
    simpa only [hqi, hq] using! hs₀
  apply hroot.trans (hs.trans _)
  have hbnd := mul_le_mul_of_nonneg_left (add_le_add henergy hmass) hS
  nlinarith only [hbnd]
end DifferentialGeometry
