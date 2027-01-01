/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.LocalCutoffBochner
import RicciFlow.Geometry.Comparison.InteriorCutoff
import RicciFlow.CheegerJiangNaber.Sharp.Energies

/-! A dimension-only interior full-energy estimate on actual Ricci-controlled balls. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Analysis
open RicciFlow.Analysis.Integration

/-- The explicit coefficient of R⁻² times gradient energy in the interior estimate. -/
def interiorBochnerConstant (n : ℕ) : ℝ := 12 * ricciCutoffBound n + 2 * ((n : ℝ) - 1)

/-- The interior constant is positive in positive dimension. -/
theorem interiorBochnerConstant_pos {n : ℕ} (hn : 1 ≤ n) : 0 < interiorBochnerConstant n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := ricci_cutoff_bound_pos (show 0 < n by omega)
  unfold interiorBochnerConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cutoff is constructed from the complete lower-Ricci geometry. The full
corrected energy on the half ball is controlled by forcing and gradient energy
on the original ball; no Hessian estimate is assumed. -/
theorem integral_halfBall_sharpScalarEnergy_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {w : M → ℝ} (hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w (riemannianBallOf g o R))
    (hFi : IntegrableOn (fun x => (laplacian (LeviCivita g) g w x) ^ 2)
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g))
    (hGi : IntegrableOn (normGradSqFun g w) (riemannianBallOf g o R)
      (riemannianVolumeMeasure I M g)) :
    (∫ x in riemannianBallOf g o (R / 2), sharpScalarEnergy g (Module.finrank ℝ E) δ w x
      ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in riemannianBallOf g o R, (laplacian (LeviCivita g) g w x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      interiorBochnerConstant (Module.finrank ℝ E) / R ^ 2 *
        (∫ x in riemannianBallOf g o R, normGradSqFun g w x
          ∂riemannianVolumeMeasure I M g) := by
  let D := 4 * ricciCutoffBound (Module.finrank ℝ E) / R ^ 2
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2
  have hnR : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E by omega)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hC := ricci_cutoff_bound_pos (show 0 < Module.finrank ℝ E by omega)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨ψ, hψ, hc, hs, hrange, hone, hG, hL⟩ :=
    exists_smooth_interior_ricci_cutoff g hg hn o hδ hR hscale hRic
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA : MeasurableSet (riemannianBallOf g o (R / 2)) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hb := setIntegral_correctedJetEnergy_le_domain_bounds g hU hA hw hψ hc hs
    (fun x => (hrange x).1) (fun x => (hrange x).2) hone hD hD hκ
    (by simpa only [κ, neg_mul] using hRic) (fun x _ => (le_abs_self _).trans (hL x))
    (fun x _ => hG x) hFi hGi
  have hdR : (δ * R) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ hR.le]
  have hκR : κ * R ^ 2 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have hh := mul_le_mul_of_nonneg_left hdR (sub_nonneg.mpr hnR)
    dsimp only [κ]
    nlinarith only [hh]
  have hDR : D * R ^ 2 = 4 * ricciCutoffBound (Module.finrank ℝ E) := by
    dsimp only [D]
    exact div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hR))
  have hcoef : D + 2 * D + 2 * κ ≤ interiorBochnerConstant (Module.finrank ℝ E) / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    unfold interiorBochnerConstant
    nlinarith only [hDR, hκR]
  have hG0 : 0 ≤ ∫ x in riemannianBallOf g o R, normGradSqFun g w x
      ∂riemannianVolumeMeasure I M g := integral_nonneg (normGradSqFun_nonneg g w)
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hG0))

end CheegerJiangNaber
