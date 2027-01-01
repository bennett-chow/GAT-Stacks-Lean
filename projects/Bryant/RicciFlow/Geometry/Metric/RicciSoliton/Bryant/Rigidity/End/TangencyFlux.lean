/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.RegularSublevel
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Vanishing of the constant drift divergence by ordinary flux

The boundary levels and their measures below are the regular level sets of the same
potential used in the drift divergence. The divergence theorem is the regular-sublevel
formula in the pinned library. One sequence of compact regular levels with area tending
to infinity suffices.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Morse

namespace BryantBlueprint

private theorem half_const_mul_area_le_flux
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {c Q : ℝ} (q d w : Y → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y ≤ Q) (hd : ∀ y, |d y| ≤ |c| / 2)
    (heq : ∀ y, d y + w y = c)
    (hi : Integrable (fun y => (q y)⁻¹ * w y) μ) :
    μ.real univ * (|c| / (2 * Q)) ≤ |∫ y, (q y)⁻¹ * w y ∂μ| := by
  let σ : ℝ := if 0 ≤ c then 1 else -1
  have hσc : σ * c = |c| := by
    unfold σ
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hσ : |σ| = 1 := by unfold σ; split <;> norm_num
  have hpoint (y : Y) : |c| / (2 * Q) ≤ σ * ((q y)⁻¹ * w y) := by
    have hsd : σ * d y ≤ |c| / 2 :=
      (le_abs_self _).trans (by simpa only [abs_mul, hσ, one_mul] using hd y)
    have hsw : |c| / 2 ≤ σ * w y := by
      have h := congrArg (σ * ·) (heq y)
      rw [mul_add, hσc] at h
      linarith
    calc
      |c| / (2 * Q) = (|c| / 2) / Q := by ring
      _ ≤ (|c| / 2) / q y := div_le_div_of_nonneg_left (by positivity) (hq y).1 (hq y).2
      _ ≤ (σ * w y) / q y := div_le_div_of_nonneg_right hsw (hq y).1.le
      _ = _ := by ring
  have h := integral_mono (integrable_const (μ := μ) (|c| / (2 * Q))) (hi.const_mul σ) hpoint
  rw [integral_const, smul_eq_mul, integral_const_mul] at h
  exact h.trans ((le_abs_self _).trans_eq (by rw [abs_mul, hσ, one_mul]))

section Geometry

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace (LevelSetSpace f s) :=
  borel (LevelSetSpace f s)
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace (LevelSetSpace f s) := ⟨rfl⟩

/-- The Riemannian measure of a regular level, for its induced metric. -/
def regularLevelMeasure (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (s : ℝ)
    (hr : ∀ x : M, f x = s → ¬ IsCriticalPointAt I f x) : Measure (LevelSetSpace f s) :=
  letI := manifoldLevelSetChartedSpace I f s f.contMDiff hr
  letI := manifoldLevelSetIsManifold I f s f.contMDiff hr
  letI : SigmaCompactSpace (LevelSetSpace f s) :=
    (isClosed_eq f.contMDiff.continuous continuous_const).sigmaCompactSpace
  riemannianVolumeMeasure (I := 𝓘(ℝ, MorseModel m)) (M := LevelSetSpace f s)
    (levelSetMetric I g f s f.contMDiff hr)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem compactLevel_of_compactSublevel {f : M → ℝ} (hf : Continuous f) {a : ℝ}
    (hcompact : IsCompact {x : M | f x ≤ a}) : CompactSpace (LevelSetSpace f a) := by
  apply isCompact_iff_compactSpace.mp
  exact hcompact.of_isClosed_subset (isClosed_eq hf continuous_const)
    (fun x hx => le_of_eq hx)

/-- A constant drift divergence vanishes when ordinary divergence is integrable, its
levelwise supremum tends to zero, and the compact regular levels have unbounded area.
The estimate requires only an upper bound and positivity of the gradient speed on these
levels. The measure, the boundary flux, and the integrability hypothesis all use `g`. -/
theorem constant_drift_divergence_eq_zero
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (W : Cₛ^∞⟮I; MorseModel (m + 1), (TangentSpace I : M → Type)⟯)
    (s : ℕ → ℝ) (hr : ∀ n x, f x = s n → ¬ IsCriticalPointAt I f x)
    (hc : ∀ n, IsCompact {x : M | f x ≤ s n})
    (ha : Tendsto (fun n => (regularLevelMeasure I g f (s n) (hr n)).real univ) atTop atTop)
    {Q : ℝ} (hQ : 0 < Q)
    (hq : ∀ n (x : LevelSetSpace f (s n)), 0 < Real.sqrt (normGradSqFun g f x.1) ∧
      Real.sqrt (normGradSqFun g f x.1) ≤ Q)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : LevelSetSpace f (s n), |divergenceG g W x.1| ≤ ε)
    (hi : Integrable (divergenceG g W) (riemannianVolumeMeasure (I := I) (M := M) g))
    {c : ℝ} (hconst : ∀ x, divergenceG g W x + mvfderiv I f x (W x) = c) :
    c = 0 := by
  by_contra hne
  let D := divergenceG g W
  let vol := riemannianVolumeMeasure (I := I) (M := M) g
  let K := ∫ x, |D x| ∂vol
  have hconstpos : 0 < |c| / (2 * Q) := div_pos (abs_pos.mpr hne) (by positivity)
  have hg := ha.eventually_gt_atTop (K / (|c| / (2 * Q)))
  obtain ⟨n, hn, hnd⟩ := (hg.and (hd (|c| / 2) (half_pos (abs_pos.mpr hne)))).exists
  let L := LevelSetSpace f (s n)
  let := manifoldLevelSetChartedSpace I f (s n) f.contMDiff (hr n)
  let := manifoldLevelSetIsManifold I f (s n) f.contMDiff (hr n)
  let : SigmaCompactSpace L :=
    (isClosed_eq f.contMDiff.continuous continuous_const).sigmaCompactSpace
  let : CompactSpace L := compactLevel_of_compactSublevel f.contMDiff.continuous (hc n)
  let μ := regularLevelMeasure I g f (s n) (hr n)
  let : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, MorseModel m))
      (levelSetMetric I g f (s n) f.contMDiff (hr n))
  let q (y : L) := Real.sqrt (normGradSqFun g f y.1)
  let d (y : L) := D y.1
  let w (y : L) := mvfderiv I f y.1 (W y.1)
  have hqc : Continuous q := Real.continuous_sqrt.comp
    ((normGradSqFun_continuous g f.contMDiff).comp continuous_subtype_val)
  have hdc : Continuous d := (divergence_g_contMDiff g W).continuous.comp continuous_subtype_val
  have hwc : Continuous w := by
    have he : w = fun y => c - d y := funext (fun y =>
      eq_sub_of_add_eq (show w y + d y = c from (add_comm _ _).trans (hconst y.1)))
    rw [he]
    exact continuous_const.sub hdc
  have hflux := half_const_mul_area_le_flux μ q d w (hq n) hnd (fun y => hconst y.1)
    (((hqc.inv₀ (fun y => (hq n y).1.ne')).mul hwc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hstokes := integral_sublevel_divergence_eq_levelSet_flux_of_isCompact
    I g f (s n) f.contMDiff (hr n) (hc n) W
  change (∫ x in {x : M | f x ≤ s n}, D x ∂vol) = ∫ y : L, (q y)⁻¹ * w y ∂μ at hstokes
  rw [← hstokes] at hflux
  have habs : |∫ x in {x : M | f x ≤ s n}, D x ∂vol| ≤ K :=
    (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)))
  exact ((div_lt_iff₀ hconstpos).mp hn).not_ge (hflux.trans habs)

end Geometry

end BryantBlueprint
