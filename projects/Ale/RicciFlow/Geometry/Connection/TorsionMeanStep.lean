/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionProjection
import RicciFlow.Geometry.Hodge.FrameTensorGauge
import RicciFlow.Geometry.Connection.GaugeCorrection
import RicciFlow.Analysis.SpecificLimits.GaugeStep

/-! # One actual torsion mean correction step

A smooth endomorphism satisfying the correction equation and quantitative
bounds constructs an actual invertible gauge and actual inverse parallel frame.
The new torsion and its genuine mean fluctuation satisfy the stated recurrence
bounds. All tensor projections, their contraction bounds, and the transported
constant-mode membership are proved dependencies. The analytic construction
and estimates for the smooth corrector remain explicit inputs.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Hodge.Frame HomConnectionGen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An actual smooth corrector gives an actual gauge step with torsion bound
`(1+24Ku)t` and genuine new fluctuation bound `48Ktu`. The new gauge,
parallel frame, metric, connection and projection are all tied to their
canonical constructions. -/
theorem exists_gauge_torsionMean_step
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (σ : Cₛ^∞⟮I; E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (R : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {t u K δ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hδK : δ ≤ K * u) (hut : u ≤ 2 * t)
    (hTbound : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (hQbound : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x)
      (D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x) ≤ u)
    (hRbound : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x) (R x) ≤ K * t * u)
    (hsmall : ∀ x v, Real.sqrt (g.inner x (σ x v) (σ x v)) ≤
      δ * Real.sqrt (g.inner x v v))
    (hcorr : ∀ x v w,
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D σ x v) w -
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D σ x w) v =
      -(D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x)
        v w + R x v w) :
    ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
    ∃ hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
      (∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + σ x) ∧
      let g' := g.gaugeMetric φ hφ
      let D' := CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D
      ∃ Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ,
      ∃ hYorth : ∀ x i j, g'.inner x (Y i x) (Y j x) = if i = j then 1 else 0,
        (∀ i x, Y i x = (φ x).symm (X i x)) ∧
        (∀ i x, D' (Y i) x = 0) ∧
        ∀ x, orderedTorsionNorm g' D' Y x ≤ (1 + 24 * K * u) * t ∧
          orderedBilinearNorm (g'.inner x) (fun i => Y i x)
            (D'.torsion x - frameTensorMeanProjection g' Y hYframe hYorth
              (frameTorsionForm g' Y) x) ≤ 48 * K * t * u := by
  have hδ1 : δ < 1 := by linarith
  obtain ⟨φ, hφσ, hφ, -, -⟩ := g.exists_gauge_id_add σ σ.contMDiff (fun _ => δ)
    (fun _ => hδ1) hsmall
  obtain ⟨Y, hY, hYframe, hYorth, hYD⟩ :=
    exists_parallel_orthonormalFrame_gaugeMetric g D X hframe horth hD φ hφ
  refine ⟨φ, hφ, hφσ, Y, hYframe, hYorth, hY, hYD, ?_⟩
  let g' := g.gaugeMetric φ hφ
  let D' := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (φ x).toLinearEquiv)
    (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D
  let T₀ := frameTensorMeanProjection g X hframe horth (frameTorsionForm g X)
  have hstep (x : M) :
      orderedBilinearNorm (g'.inner x) (fun i => Y i x)
          (D'.torsion x - T₀.gaugeBilinear φ hφ x) ≤ 24 * K * t * u ∧
        orderedTorsionNorm g' D' Y x ≤ (1 + 24 * K * u) * t := by
    have hh := torsion_gauge_residual_bounds g D X Y hframe φ hφ σ hφσ x (horth x)
      (fun i => hY i x) (T₀ x) (D.torsion x - T₀ x) (R x)
      (by intro v w; simp only [_root_.sub_apply]; abel)
      (hcorr x) hδ0 hδ1 (hsmall x)
    have hs := Real.torsion_gauge_one_step_bounds ht hu hK hδ0 hδ hδK hut
      (orderedBilinearNorm_torsionMeanProjection_le g D X hframe horth hD hTbound x)
      (hQbound x) (hRbound x)
    exact ⟨hh.2.1.trans hs.1, hh.2.2.trans hs.2⟩
  intro x
  refine ⟨(hstep x).2, ?_⟩
  have hres (y : M) : orderedBilinearNorm (g'.inner y) (fun i => Y i y)
      (frameTensor Y (frameTorsionForm g' Y) y - T₀.gaugeBilinear φ hφ y) ≤
        24 * K * t * u := by
    rw [frameTensor_torsionForm g' D' Y hYframe hYorth hYD]
    exact (hstep y).1
  have hq := orderedBilinearNorm_newComplement_le_gauge_residual X Y φ hφ hY
    g hframe horth hYframe hYorth (frameTorsionForm g X) (frameTorsionForm g' Y) hres x
  rw [frameTensor_torsionForm g' D' Y hYframe hYorth hYD] at hq
  convert hq using 1; ring

end DifferentialGeometry
