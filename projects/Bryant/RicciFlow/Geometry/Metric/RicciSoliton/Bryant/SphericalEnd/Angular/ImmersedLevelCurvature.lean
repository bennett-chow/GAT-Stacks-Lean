/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedCurvatureBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCurvatureInput
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling

/-! # All-order compactness estimates for original dilated potential levels -/

noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology NNReal
namespace BryantBlueprint.SphericalEnd
open NormalEndChart BryantLaw
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace L] [ChartedSpace (Euc 3) L] [IsManifold I₃ ∞ L] [T3Space L]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {h : ℕ → SmoothRiemannianMetric I₃ L} {F : ℕ → L → M}

private theorem rescale_curvature {e : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Euc e) N] [IsManifold (𝓡 e) ∞ N] [T3Space N]
    (G : SmoothRiemannianMetric (𝓡 e) N) {d : ℝ} (hd : 0 < d) (j : ℕ) (x : N) :
    curvDerivNorm j (scaleMetric (d^2) (sq_pos_of_pos hd) G) x =
      curvDerivNorm j G x / d^(2+j) := by
  rw [curvDerivNorm_scaleMetric, Real.sqrt_sq hd.le, pow_add]

private theorem eventually_on_levels {X : Type*} {P : ℕ × X → Prop} :
    (∀ᶠ z in comap Prod.fst atTop, P z) ↔ (∀ᶠ n in atTop, ∀ q, P (n,q)) := by
  rw [eventually_comap]
  apply eventually_congr
  exact .of_forall fun n => ⟨fun h q => h (n,q) rfl, fun h ⟨i,q⟩ hi => by
    change i = n at hi
    simpa only [hi] using h q⟩

/-- Ambient covariant curvature bounds on a sequence of actual shrinking-length-scale
potential levels give all intrinsic curvature bounds for their actual induced metrics
at the same scales. Only positivity of the constant Hamilton energy is required. -/
theorem uniform_curvature_of_scaled_potential_levels (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hE : 0 < E) (he : ∀ x, hamiltonEnergy g f x = E)
    (H : ∀ n, IsPotentialLevelImmersion g f (h n) (F n))
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    (hcurv : ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : L,
      curvDerivNorm j (scaleMetric (d n ^ 2) (sq_pos_of_pos (hd n)) g) (F n q) ≤ B) :
    ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : L,
      curvDerivNorm j (scaleMetric (d n ^ 2) (sq_pos_of_pos (hd n)) (h n)) q ≤ B := by
  let p (z : ℕ × L) := F z.1 z.2
  let w (z : ℕ × L) : ℝ≥0 := ⟨d z.1,(hd _).le⟩
  let l : Filter (ℕ × L) := comap Prod.fst atTop
  have h1 : ∀ᶠ z in l, w z ≤ 1 := eventually_on_levels.mpr
    ((hzero.eventually_lt_const zero_lt_one).mono fun n hn _ => by exact hn.le)
  have hRm : ScaledTensorJets g l p w (metricRm04 g) 2 := by
    apply scaledTensorJets_of_single
    intro j
    obtain ⟨B, hb⟩ := hcurv j
    refine ⟨max B 0, le_max_right _ _, eventually_on_levels.mpr ?_⟩
    filter_upwards [hb] with n hn q
    have hv := hn q
    rw [rescale_curvature g (hd n)] at hv
    have hsize : covariantJetSize g (metricRm04 g) j (p (n,q)) =
        curvDerivNorm j g (F n q) := by
      rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
      rfl
    rw [hsize]
    exact (div_le_iff₀ (pow_pos (hd n) _)).mp (hv.trans (le_max_left ..))
  obtain ⟨C, hC⟩ := hcurv 0
  have hc (x : M) : metricScalarAt g x + normGradSqFun g f x = (√E)^2 := by
    rw [Real.sq_sqrt hE.le]
    exact he x
  have hg := SteadyTranslation.calibrated_central_unit_speed g f (Real.sqrt_pos.mpr hE) F d hd
    hzero C hC hc 2 (by norm_num)
  have hcal : ∀ᶠ n in atTop, ∀ q, E/2 ≤ normGradSqFun g f (F n q) ∧
      normGradSqFun g f (F n q) ≤ 2*E := by
    filter_upwards [hg] with n hn q
    have ht := hn q
    change 1 ≤ 2 * (normGradSqFun g f (F n q) / (√E)^2) ∧ _ at ht
    rw [Real.sq_sqrt hE.le] at ht
    obtain ⟨hl, hh⟩ := ht
    rw [← mul_div_assoc, le_div_iff₀ hE, one_mul] at hl
    exact ⟨by linarith only [hl], (div_le_iff₀ hE).mp hh⟩
  have hG : ∀ᶠ z in l, normGradSqFun g f (p z) ≤ 2*E :=
    eventually_on_levels.mpr (hcal.mono fun n hn q => (hn q).2)
  intro j
  obtain ⟨K, hK, hh⟩ := hRm.levelCurvature hs E h1 (by positivity : 0 ≤ 2*E) hG j 0
  let D := √((3:ℝ)^(4+j)) / (E/2)^(j+1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D*K, ?_⟩
  filter_upwards [hcal, eventually_on_levels.mp hh] with n hn hbound q
  have hρ (y : L) : E/2 ≤ E-metricScalarAt g (F n y) := by
    have hc := he (F n y)
    change metricScalarAt g (F n y) + normGradSqFun g f (F n y) = E at hc
    linarith only [hc, (hn y).1]
  have hu := (H n).curvature_le_numerator hs he (fun y => by linarith only [hρ y, hE]) j q
    (half_pos hE) (hρ q)
  rw [rescale_curvature (h n) (hd n)]
  apply (div_le_iff₀ (pow_pos (hd n) _)).mpr
  apply hu.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound q 0 le_rfl) hD

end BryantBlueprint.SphericalEnd
