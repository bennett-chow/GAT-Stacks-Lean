/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Endpoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.MatchedComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Flat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Reconstruction.Eikonal

/-! # Smooth matched-end rigidity across the positive mass step

The reference flatness equation is deduced from the actual flattened Bryant metric.
The shift in the mass chart is forced first to be nonnegative and then to vanish.
-/

open Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => DifferentialGeometry.euclideanMetric (E := Euc 4)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace N] [ChartedSpace (Euc 4) N] [IsManifold I₄ ∞ N] [T3Space N]
  {g : SmoothRiemannianMetric I₄ M} {gB : SmoothRiemannianMetric I₄ N}
  {f : C^∞⟮I₄, M; ℝ⟯} {fB : C^∞⟮I₄, N; ℝ⟯}

omit [T3Space N] in
/-- A particular scalar profile and its potential are jointly realized on every model level. -/
theorem PolarData.exists_on_level (ref : PolarData gB fB) {z : ℝ} (hz : 0 ≤ z) :
    ∃ q, fB q = z ∧ metricScalarAt gB q = ref.scalar z := by
  rcases hz.eq_or_lt with rfl | hz
  · exact ⟨ref.tip, ref.tip_potential, ref.tip_scalar.symm⟩
  let x : Euc 4 := z • EuclideanSpace.single 0 (1 : ℝ)
  have hx : ‖x‖ = z := by simp [x, norm_smul, PiLp.norm_single, abs_of_pos hz]
  have hx' : x ∈ ref.chart.source := by
    rw [ref.source_eq]
    change 0 < ‖x‖
    rwa [hx]
  exact ⟨ref.chart x, (ref.potential_eq x hx').trans hx,
    (ref.scalar_eq x hx').trans (congrArg ref.scalar hx)⟩

variable [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- Both curvature and potential come from the same Bryant point in the flatness equation. -/
theorem PolarData.flat_profile_identity (ref : PolarData gB fB)
    (hmodel : NormalizedSmoothSoliton gB fB) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (D : N ≃ₘ⟮I₄, I₄⟯ Euc 4) (hD : Diffeomorph.pullbackMetricCross δ D =
      conformalMetricOfContDiff gB (fun p => φ (fB p)) (hφ.contMDiff.comp fB.contMDiff))
    {z : ℝ} (hz : 0 ≤ z) :
    6 * (1 - ref.scalar z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      ref.scalar z * (1 - 6 * deriv φ z) := by
  obtain ⟨q, hq, hRq⟩ := ref.exists_on_level hz
  have he := CheegerGromovCompactness.metricScalar_cross δ D q
  rw [hD, hmodel.scalar_conformal_profile hφ, euclideanMetric_scalarCurvature, hq, hRq] at he
  have h := (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)
  linarith only [h]

/-- Eikonal and positive mass use the matched, nonnegative phase. -/
theorem HasMatchedEnd.phase_nonneg {B b : ℝ → ℝ} {c : ℝ} (hm : HasMatchedEnd g f B b c)
    (hs : NormalizedSmoothSoliton g f) (href : ReferenceScalar B)
    (hB : ContDiff ℝ ∞ B) (hB0 : B 0 = 1) (hB' : deriv B 0 = -(1 / 2)) : 0 ≤ c := by
  by_contra! hc
  have hslide := hm.slide hs href hB hB0
  rw [max_eq_left hc.le] at hslide
  have heq := BryantComparison.zero_shift_scalar hs hB hB0 hB' (fun z hz => (href.range_pos hz).2)
    (fun z hz => href.equation z hz) (by simpa only [add_zero] using hslide)
  exact hc.ne (hm.phase_eq_of_scalar_eq href (d := 0) (by simpa only [add_zero] using heq))

/-- Given the isometry delivered by the positive mass theorem, comparison, isolated tips
and Euclidean eikonal rigidity identify the soliton, including its potential. -/
theorem HasMatchedEnd.identifies_of_flattening (ref : PolarData gB fB)
    (hs : NormalizedSmoothSoliton g f) (hmodel : NormalizedSmoothSoliton gB fB)
    {c : ℝ} (hm : HasMatchedEnd g f ref.scalar ref.radius c) (href : ReferenceScalar ref.scalar)
    (hB : ContDiff ℝ ∞ ref.scalar) (hB0 : ref.scalar 0 = 1)
    (hB' : HasDerivAt ref.scalar (-(1 / 2 : ℝ)) 0)
    {φ ρ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hρ₀ : ρ 0 = 0) (hρmono : StrictMonoOn ρ (Ici 0))
    (hρct : ContinuousOn ρ (Ici 0)) (hρsmooth : ContDiffOn ℝ 2 ρ (Ioi 0))
    (hρ' : ∀ z > 0, HasDerivAt ρ (Real.exp (φ z) / Real.sqrt (1 - ref.scalar z)) z)
    (D : N ≃ₘ⟮I₄, I₄⟯ Euc 4) (hD : Diffeomorph.pullbackMetricCross δ D =
      conformalMetricOfContDiff gB (fun p => φ (fB p)) (hφ.contMDiff.comp fB.contMDiff))
    (hrad : ∀ q, ρ (fB q) = ‖D q‖) (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4)
    (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p + c))
        ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) :
    Identifies g f gB fB := by
  have hc := hm.phase_nonneg hs href hB hB0 hB'.deriv
  have hflat := fun z hz => ref.flat_profile_identity hmodel hφ D hD (z := z) hz
  have hlt := fun (z : ℝ) (hz : 0 < z) => (href.range_pos hz).2
  obtain ⟨rfl, hR⟩ := hs.phase_zero_of_euclidean_pullback hφ hB0 hB' hlt hflat hc E hE
  have hE₀ : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p)) (hφ.contMDiff.comp f.contMDiff) := by
    simpa only [add_zero] using hE
  have hD₀ := BryantComparison.discrete_zero_set hs hB hB0 hB'.deriv (fun p => (hR p).ge)
  have hpos (z : ℝ) (hz : 0 < z) : 0 < ρ z := hρ₀ ▸ hρmono self_mem_Ici hz.le hz
  obtain ⟨a, ha⟩ := hs.exists_center_of_flattening hφ hρ₀ hρct hpos hρsmooth hρ' hlt hR hD₀ E hE₀
  exact identifies_of_euclidean_radii hφ hρmono.injOn hs.2.2.2.2.2.1 hmodel.2.2.2.2.2.1
    E D a hE₀ hD ha hrad

end BryantBlueprint
