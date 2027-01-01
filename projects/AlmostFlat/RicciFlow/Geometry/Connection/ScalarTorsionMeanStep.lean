/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.TorsionMeanStep
import RicciFlow.Geometry.Hodge.FrameCorrectorEquation
import RicciFlow.Geometry.Hodge.FrameCorrectorNorm

/-! # Actual torsion correction from smooth scalar correctors

The smooth scalar family constructs the endomorphism, its correction equation,
and its geometric residual. Only the actual scalar quantitative estimates
remain inputs; no tensor correction equation or residual bound is assumed.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
open DifferentialForm (normalizedMetric toFormL2)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantitative scalar correctors produce an actual smooth gauge, inverse
parallel orthonormal frame, and the genuine torsion mean recurrences. The
scalar residual includes both Q d(theta+alpha) and Pi d alpha. The actual
residual against the transported old mean is retained before projection. -/
theorem exists_gauge_torsionMean_step_of_scalar_corrector
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : ι → DifferentialForm I M 1)
    {t u Kσ Kρ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hKσ : 0 ≤ Kσ) (hKρ : 0 ≤ Kρ)
    (hsmall : Kσ * u ≤ 1 / 2) (hut : u ≤ 2 * t)
    (hTbound : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (hQbound : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x)
      (D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x) ≤ u)
    (hαbound : ∀ x, Real.sqrt (∑ a, (normalizedMetric g 1).inner x (α a x) (α a x)) ≤ Kσ * u)
    (hρbound : ∀ x,
      let ρ := fun a =>
        frameMeanComplement g X hframe horth 2
          (DifferentialForm.exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a)) +
        frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (DifferentialForm.exteriorDerivative (α a)))
      Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x)) ≤ Kρ * t * u) :
    ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
    ∃ hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
      (∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + frameEndomorphism X α x) ∧
      let g' := g.gaugeMetric φ hφ
      let D' := CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D
      ∃ Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ,
      ∃ hYorth : ∀ x i j, g'.inner x (Y i x) (Y j x) = if i = j then 1 else 0,
        (∀ i x, Y i x = (φ x).symm (X i x)) ∧
        (∀ i x, D' (Y i) x = 0) ∧
        ∀ x, orderedTorsionNorm g' D' Y x ≤ (1 + 24 * (Kσ + Kρ) * u) * t ∧
          orderedBilinearNorm (g'.inner x) (fun i => Y i x)
            (D'.torsion x - frameTensorMeanProjection g' Y hYframe hYorth
              (frameTorsionForm g' Y) x) ≤ 48 * (Kσ + Kρ) * t * u ∧
          orderedBilinearNorm (g'.inner x) (fun i => Y i x)
            (D'.torsion x -
              (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X)).gaugeBilinear
                φ hφ x) ≤ 24 * (Kσ + Kρ) * t * u := by
  let ρ := fun a =>
    frameMeanComplement g X hframe horth 2
      (DifferentialForm.exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a)) +
    frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (DifferentialForm.exteriorDerivative (α a)))
  let σ := frameEndomorphism X α
  let R := fun x => frameTensor X ρ x - (compL ℝ _ _ _ (σ x)).comp (D.torsion x)
  have hRbound (x : M) : orderedBilinearNorm (g.inner x) (fun i => X i x) (R x) ≤
      (Kσ + Kρ) * t * u := by
    have hh := orderedBilinearNorm_frameCorrectorResidual_le g X hframe horth α ρ x
      (D.torsion x)
    apply hh.trans
    calc
      _ ≤ Kρ * t * u + (Kσ * u) * t := by
        apply add_le_add (hρbound x)
        exact mul_le_mul (hαbound x) (hTbound x) (Real.sqrt_nonneg _)
          (mul_nonneg hKσ hu)
      _ = _ := by ring
  have hmetric (x : M) (v : TangentSpace I x) :
      Real.sqrt (g.inner x (σ x v) (σ x v)) ≤
        (Kσ * u) * Real.sqrt (g.inner x v v) :=
    (frameEndomorphism_metric_norm_le g X horth α x v).trans
      (mul_le_mul_of_nonneg_right (hαbound x) (Real.sqrt_nonneg _))
  obtain ⟨φ, hφ, hφσ, Y, hYframe, hYorth, hY, hYD, hfinal⟩ :=
    exists_gauge_torsionMean_step g D X hframe horth hD σ R
    ht hu (add_nonneg hKσ hKρ) (mul_nonneg hKσ hu) hsmall
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKρ) hu) hut
    hTbound hQbound hRbound hmetric
    (frameEndomorphism_correction_eq g D X hframe horth hD α)
  refine ⟨φ, hφ, hφσ, Y, hYframe, hYorth, hY, hYD, fun x =>
    ⟨(hfinal x).1, (hfinal x).2, ?_⟩⟩
  let T₀ := frameTensorMeanProjection g X hframe horth (frameTorsionForm g X)
  have hh := torsion_gauge_residual_bounds g D X Y hframe φ hφ σ hφσ x (horth x)
    (fun i => hY i x) (T₀ x) (D.torsion x - T₀ x) (R x)
    (by intro v w; simp only [_root_.sub_apply]; abel)
    (frameEndomorphism_correction_eq g D X hframe horth hD α x)
    (mul_nonneg hKσ hu) (by linarith : Kσ * u < 1) (hmetric x)
  have hs := Real.torsion_gauge_one_step_bounds ht hu (add_nonneg hKσ hKρ)
    (mul_nonneg hKσ hu) hsmall
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKρ) hu) hut
    (orderedBilinearNorm_torsionMeanProjection_le g D X hframe horth hD hTbound x)
    (hQbound x) (hRbound x)
  exact hh.2.1.trans hs.1

end DifferentialGeometry
