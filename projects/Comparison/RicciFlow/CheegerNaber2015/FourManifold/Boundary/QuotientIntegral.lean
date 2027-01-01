/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.BoundaryIntegral
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.ChernDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-! # Descent of the corrected Chern boundary integral through the finite collar cover -/

noncomputable section
open MeasureTheory TopologicalSpace Set Manifold Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Integral.Measure HarmonicRadius
local notation "V₄" => Coordinates 4
local notation "S₃" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

section LocalCover
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  [m : MeasurableSpace M] [hm : BorelSpace M] [n : MeasurableSpace N] [hn : BorelSpace N]

/-- Exact multiplicity formula in the caller's Borel measurable structures. -/
theorem lintegral_finite_metric_cover (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) {π : M → N} (hp : IsLocalDiffeomorph I I ∞ π)
    (hpull : localPullMetric h π hp = g) (k : ℕ) (hc : ∀ y : N, {x | π x = y}.encard = k)
    (F : N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (π x) ∂borelMetricVolume g) = (k:ℝ≥0∞)*∫⁻ y, F y ∂borelMetricVolume h := by
  have he := hm.measurable_eq
  have he' := hn.measurable_eq
  subst m; subst n
  let : MeasurableSpace M := borel M
  let : MeasurableSpace N := borel N
  change (∫⁻ x, F (π x) ∂riemannianVolumeMeasure I M g) =
    (k:ℝ≥0∞)*∫⁻ y, F y ∂riemannianVolumeMeasure I N h
  rw [← lintegral_map hF hp.contMDiff.continuous.measurable,
    riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric g h hp hpull k hc,
    lintegral_smul_measure,smul_eq_mul]

end LocalCover

/-- The principal-frame density on the actual quotient boundary. Orthogonal directions
may be chosen separately at each point. No regularity of individual eigenvectors is needed. -/
theorem enorm_integral_chernDensity_le_of_lifted_slice
    {M Q : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
    [TopologicalSpace Q] [ChartedSpace (Coordinates 3) Q] [IsManifold (𝓡 3) ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (g : SmoothRiemannianMetric (𝓡 4) M) (φ : V₄ → M)
    (G : SmoothRiemannianMetric (𝓡 4) V₄) {r : ℝ} (hr : 0 < r)
    (h : SmoothRiemannianMetric (𝓡 3) Q) {π : S₃ → Q} (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
    (hpull : localPullMetric h π hp = sphereSliceMetric G r hr)
    {k : ℕ} (hk : 0 < k) (hc : ∀ y : Q, {u : S₃ | π u = y}.encard = k)
    (Ψ : Q → ℝ) (hΨ : Measurable Ψ)
    (hg : ∀ u : S₃, ∀ v w : V₄, G.inner (r • u.val) v w =
      g.inner (φ (r • u.val)) (mfderiv (𝓡 4) (𝓡 4) φ (r • u.val) v)
        (mfderiv (𝓡 4) (𝓡 4) φ (r • u.val) w))
    (hII : ∀ u : S₃, ∀ v : V₄, G.inner (r • u.val) v v = 1 → inner ℝ (r • u.val) v = 0 →
      |levelSecondForm G gaussianPotential (r • u.val) v v| ≤ 104)
    (hprincipal : ∀ u : S₃, ∃ e : Fin 3 → V₄,
      (∀ i, G.inner (r • u.val) (e i) (e i) = 1) ∧
      (∀ i j, i ≠ j → G.inner (r • u.val) (e i) (e j) = 0) ∧
      (∀ i, inner ℝ (r • u.val) (e i) = 0) ∧
      Ψ (π u) = chernBoundaryPolynomial
        (fun i => levelSecondForm G gaussianPotential (r • u.val) (e i) (e i))
        (fun i => Geometry.Riemannian.sectionalCurvature g (φ (r • u.val))
          (mfderiv (𝓡 4) (𝓡 4) φ (r • u.val) (e (i+1)))
          (mfderiv (𝓡 4) (𝓡 4) φ (r • u.val) (e (i+2))))) :
    ‖∫ q, Ψ q ∂borelMetricVolume h‖ₑ ≤
      ENNReal.ofReal ((2*104^3+3*104)/(4*Real.pi^2)) *
        ∫⁻ u : S₃, 1+ENNReal.ofReal (riemannCurvatureNorm g (φ (r • u.val)))
          ∂borelMetricVolume (sphereSliceMetric G r hr) := by
  let ν := borelMetricVolume (sphereSliceMetric G r hr)
  let C : ℝ := (2*104^3+3*104)/(4*Real.pi^2)
  have hcmp (u : S₃) : ‖Ψ (π u)‖ₑ ≤ ENNReal.ofReal C *
      (1+ENNReal.ofReal (riemannCurvatureNorm g (φ (r • u.val)))) := by
    let z := r • u.val
    let R := riemannCurvatureNorm g (φ z)
    have hR : 0 ≤ R := riemannCurvatureNorm_nonneg g _
    obtain ⟨e,he,ho,ht,hpr⟩ := hprincipal u
    have hb := abs_chernBoundaryDensity_le g (φ z)
      (fun i => mfderiv (𝓡 4) (𝓡 4) φ z (e i))
      (fun i => levelSecondForm G gaussianPotential z (e i) (e i)) (by norm_num : (0:ℝ) ≤ 104)
      (fun i => (hg u _ _).symm.trans (he i)) (fun i j hij => (hg u _ _).symm.trans (ho i j hij))
      (fun i => hII u _ (he i) (ht i))
    rw [Real.enorm_eq_ofReal_abs,hpr]
    change _ ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal R)
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hR,
      ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply hb.trans
    change (2*104^3+3*104*R)/(4*Real.pi^2) ≤ C*(1+R)
    dsimp [C]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hcover := lintegral_finite_metric_cover (sphereSliceMetric G r hr) h hp hpull k hc
    (fun q => ‖Ψ q‖ₑ) hΨ.enorm
  calc
    _ ≤ ∫⁻ q, ‖Ψ q‖ₑ ∂borelMetricVolume h := enorm_integral_le_lintegral_enorm _
    _ ≤ (k:ℝ≥0∞) * ∫⁻ q, ‖Ψ q‖ₑ ∂borelMetricVolume h := le_mul_of_one_le_left'
      (by exact_mod_cast hk : (1:ℝ≥0∞) ≤ k)
    _ = ∫⁻ u : S₃, ‖Ψ (π u)‖ₑ ∂ν := hcover.symm
    _ ≤ ∫⁻ u : S₃, ENNReal.ofReal C * (1+ENNReal.ofReal
        (riemannCurvatureNorm g (φ (r • u.val)))) ∂ν := lintegral_mono hcmp
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end DifferentialGeometry.FourManifold
