/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ShrinkerSublevelFlux
import RicciFlow.VolumeDichotomy.ShrinkerSublevelBalls
import RicciFlow.VolumeDichotomy.ShrinkerModifiedVolume
import RicciFlow.VolumeDichotomy.SublevelRamp
import DifferentialGeometry.Geometry.Metric.RicciSoliton.MunteanuWang

/-! # The Chow–Lu–Yang asymptotic volume ratio in dimension four

GSM 235, `tex/GRS-Chap-4.tex`, Theorem 4.14 (`Thm AVR Exists`).
The primitives of the strict sublevel volumes have left derivatives at every
level. Green's identity with the ramp test recovers the numerator of the
modified volume ratio as such a primitive. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Volume of the strict potential sublevel. -/
def potentialSublevelVolume (g : SmoothRiemannianMetric I M) (f : M → ℝ) (t : ℝ) : ℝ :=
  (riemannianVolumeMeasure I M g).real {x | f x < t}

/-- Integral of scalar curvature on the strict potential sublevel. -/
def potentialSublevelScalar (g : SmoothRiemannianMetric I M) (f : M → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {x | f x < t}, metricScalarAt g x ∂(riemannianVolumeMeasure I M g)

private theorem sublevel_numerator_eq_integral_ramp
    (h : FourDimensionalShrinker g f) (t : ℝ) :
    t * potentialSublevelVolume g f t - potentialSublevelScalar g f t =
      ∫ x, max (t - f x) 0 * (3 - metricScalarAt g x) ∂(riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  let μ := riemannianVolumeMeasure I M g
  let U := {x : M | f x < t}
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hK := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h.normalized
    (normalizedGradientRicciSoliton_potential_isProperMap h.normalized) t
  have hsub : U ⊆ {x : M | f x ≤ t} := by
    intro x hx
    exact (show f x < t from hx).le
  have hint {v : M → ℝ} (hv : Continuous v) : IntegrableOn v U μ :=
    (hv.continuousOn.integrableOn_compact hK).mono_set hsub
  have hS := (metricScalar_smooth g).continuous
  have hF := f.contMDiff.continuous
  have hN := normGradSqFun_continuous g f.contMDiff
  have hflux := normalizedGradientRicciSoliton_integral_normGradSq_eq_ramp_scalar h.normalized t hK
  rw [h.dimension] at hflux
  norm_num at hflux
  change (∫ x in U, normGradSqFun g f x ∂μ) =
    ∫ x in U, (t - f x) * (2 - metricScalarAt g x) ∂μ at hflux
  have heq : ∫ x in U, t - metricScalarAt g x ∂μ =
      ∫ x in U, (t - f x) + normGradSqFun g f x ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by linarith [h.normalized.2.2 x]
  change t * μ.real U - (∫ x in U, metricScalarAt g x ∂μ) = _
  rw [integral_sub (hint continuous_const) (hint hS), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at heq
  calc
    _ = ∫ x in U, (t - f x) + normGradSqFun g f x ∂μ := heq
    _ = ∫ x in U, (t - f x) + (t - f x) * (2 - metricScalarAt g x) ∂μ := by
      have hgap : IntegrableOn (fun x => t - f x) U μ := hint (continuous_const.sub hF)
      have hprod : IntegrableOn (fun x => (t - f x) * (2 - metricScalarAt g x)) U μ :=
        hint ((continuous_const.sub hF).mul (continuous_const.sub hS))
      rw [integral_add hgap (hint hN), hflux, integral_add hgap hprod]
    _ = ∫ x in U, max (t - f x) 0 * (3 - metricScalarAt g x) ∂μ := by
      apply setIntegral_congr_fun (isOpen_lt hF continuous_const).measurableSet
      intro x hx
      have hxt : f x < t := hx
      simp only [max_eq_left (sub_nonneg.mpr hxt.le)]
      ring
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxt : t ≤ f x := le_of_not_gt hx
      simp [max_eq_right (sub_nonpos.mpr hxt)])

/-- The left derivative of the modified-volume numerator on every strict
sublevel. The ramp has left derivative zero at points on the level itself. -/
theorem hasDerivWithinAt_sublevelVolumeNumerator
    (h : FourDimensionalShrinker g f) (t : ℝ) :
    HasDerivWithinAt (fun s => s * potentialSublevelVolume g f s - potentialSublevelScalar g f s)
      (3 * potentialSublevelVolume g f t - potentialSublevelScalar g f t) (Iic t) t := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  let μ := riemannianVolumeMeasure I M g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hK := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h.normalized
    (normalizedGradientRicciSoliton_potential_isProperMap h.normalized) t
  have hS := (metricScalar_smooth g).continuous
  have hw : Continuous (fun x => 3 - metricScalarAt g x) := continuous_const.sub hS
  have hd := hasDerivWithinAt_integral_sublevelRamp (μ := μ) f.contMDiff.continuous hw t hK
  have hsub : {x : M | f x < t} ⊆ {x : M | f x ≤ t} := by
    intro x hx
    exact (show f x < t from hx).le
  have hI {v : M → ℝ} (hv : Continuous v) : IntegrableOn v {x | f x < t} μ :=
    (hv.continuousOn.integrableOn_compact hK).mono_set hsub
  rw [integral_sub (hI continuous_const) (hI hS), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hd
  exact hd.congr_of_mem (fun s _ => sublevel_numerator_eq_integral_ramp h s) self_mem_Iic

/-- Monotonicity holds on the entire closed ray, including critical values of the potential. -/
theorem antitoneOn_modifiedVolume_of_fourDimensionalShrinker
    (h : FourDimensionalShrinker g f) :
    AntitoneOn (shrinkerModifiedVolume (potentialSublevelVolume g f) (potentialSublevelScalar g f))
      (Ici 3) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hK := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h.normalized
    (normalizedGradientRicciSoliton_potential_isProperMap h.normalized)
  apply shrinkerModifiedVolume_antitoneOn
  · simp_rw [sublevel_numerator_eq_integral_ramp h]
    exact (continuous_integral_sublevelRamp f.contMDiff.continuous
      (continuous_const.sub (metricScalar_smooth g).continuous) hK).continuousOn
  · exact fun t _ => hasDerivWithinAt_sublevelVolumeNumerator h t
  · exact fun _ _ => integral_nonneg
      (fun x => normalizedGradientRicciSoliton_scalar_nonneg h.normalized x)

/-- The unnormalized ball ratio at every center is one sixteenth of the
limiting modified volume. -/
theorem exists_modifiedVolume_limit_and_ballVolumeRatioLimit
    (h : FourDimensionalShrinker g f) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (shrinkerModifiedVolume (potentialSublevelVolume g f) (potentialSublevelScalar g f))
        atTop (𝓝 (16 * L)) ∧ ∀ o : M, BallVolumeRatioLimit g o L := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have hA (t : ℝ) : potentialSublevelScalar g f t ≤ 2 * potentialSublevelVolume g f t := by
    have hK := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h.normalized
      (normalizedGradientRicciSoliton_potential_isProperMap h.normalized) t
    have hh := normalizedGradientRicciSoliton_integral_scalar_le_rank_half_mul_volume_on_lt_sublevel
      h.normalized t hK
    rw [h.dimension] at hh
    norm_num at hh
    exact hh
  have hS (t : ℝ) : 0 ≤ potentialSublevelScalar g f t :=
    integral_nonneg (fun x => normalizedGradientRicciSoliton_scalar_nonneg h.normalized x)
  obtain ⟨C, hC, hP⟩ := shrinkerModifiedVolume_exists_limit
    (antitoneOn_modifiedVolume_of_fourDimensionalShrinker h)
    (fun _ _ => ENNReal.toReal_nonneg) (fun t _ => hA t)
  have hV := shrinkerVolumeRatio_tendsto_of_modified hP (fun t _ => hS t) (fun t _ => hA t)
  obtain ⟨o, ho⟩ := ballVolumeRatioLimit_of_time_potential_sublevel_limit h hV
  exact ⟨C / 16, by positivity, by simpa only [show 16 * (C / 16) = C by ring] using hP,
    ballVolumeRatioLimit_all_centers h.normalized ho⟩

/-- Chow–Lu–Yang existence of the finite asymptotic volume ratio (GSM 235, Theorem 4.14). -/
theorem exists_ballVolumeRatioLimit_of_fourDimensionalShrinker [T2Space (TangentBundle I M)] :
    FourDimensionalShrinker g f → ∃ (o : M) (L : ℝ), BallVolumeRatioLimit g o L := by
  intro h
  obtain ⟨L, _, _, hall⟩ := exists_modifiedVolume_limit_and_ballVolumeRatioLimit h
  obtain ⟨o⟩ := ‹ConnectedSpace M›.toNonempty
  exact ⟨o, L, hall o⟩

end RicciFlow.VolumeDichotomy
