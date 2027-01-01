/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicCharts
import HarmonicMaps.Analysis.Integration.ParametricCompactVectorTest
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume

import HarmonicMaps.Analysis.Integration.ParametricDivergence

/-! # Weak coordinate pairing in an actual parametrization

Compact Jacobian-weighted fields test the original intrinsic weak gradient.
The same positive Jacobian cancels from the actual metric-volume integrals.
This pairing identity does not assume differentiability of the original map.

The compact-testing pattern follows IntrinsicCharts.lean, whose adapted
DifferentialGeometry WeakChartTest material remains under Apache License 2.0;
see LICENSES/DifferentialGeometry-Apache-2.0.txt and the associated NOTICE.
Here the arbitrary actual parametrization and orthonormal metric-volume
transport replace the atlas-specific chart formulas. Upstream revision:
10ddf1ae376ca4679fbeca5631e37de9f1a32342.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The retained rough intrinsic gradient gives the coordinate weak pairing
against every compact scalar test in an arbitrary actual smooth parametrization. -/
theorem HasWeakRiemannianGradLp.parametric_pairing_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : LocallyIntegrable u (riemannianVolumeMeasure I M g))
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Ψ.source) (w : E) :
    (∫ z in Ψ.source,
      g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w) * φ z ∂volume) =
      -∫ z in Ψ.source, u (Ψ z) * fderiv ℝ φ z w ∂volume := by
  classical
  borelize E
  let b := stdOrthonormalBasis ℝ E
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨X, hXc, _hXs, hXval, hXt⟩ :=
    exists_compact_parametric_vector_test g Ψ b hφ hcφ hsφ w
  have hleft := hG.pairing_integrable_of_hasCompactSupport hGn X hXc
  have hright : Integrable (fun x => u x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) := by
    simpa only [smul_eq_mul] using
      hu.integrable_smul_right_of_hasCompactSupport
        (divergence_g_contMDiff g X).continuous (hasCompactSupport_divergence_g g hXc)
  have hlzero (x : M) (hx : x ∉ Ψ.target) : g.inner x (G x) (X x) = 0 := by
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hXt h)
    rw [hzero, map_zero]
  have hrzero (x : M) (hx : x ∉ Ψ.target) : u x * divergenceG g X x = 0 := by
    have hd : divergenceG g X x = 0 := by
      by_contra hn
      exact hx (hXt (support_divergence_g_subset g X hn))
    rw [hd, mul_zero]
  have hl := integral_image_param_orthonormal g Ψ₁ b
    (fun x => g.inner x (G x) (X x)) Ψ.open_source.measurableSet Subset.rfl
      hleft.aestronglyMeasurable.restrict
  have hr := integral_image_param_orthonormal g Ψ₁ b
    (fun x => u x * divergenceG g X x) Ψ.open_source.measurableSet Subset.rfl
      hright.aestronglyMeasurable.restrict
  change (∫ x in Ψ '' Ψ.source, g.inner x (G x) (X x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ z in Ψ.source, orthonormalParamDensity g Ψ b z •
      g.inner (Ψ z) (G (Ψ z)) (X (Ψ z)) ∂volume at hl
  change (∫ x in Ψ '' Ψ.source, u x * divergenceG g X x
      ∂riemannianVolumeMeasure I M g) =
    ∫ z in Ψ.source, orthonormalParamDensity g Ψ b z •
      (u (Ψ z) * divergenceG g X (Ψ z)) ∂volume at hr
  rw [Ψ.toPartialEquiv.image_source_eq_target,
    setIntegral_eq_integral_of_forall_compl_eq_zero hlzero] at hl
  rw [Ψ.toPartialEquiv.image_source_eq_target,
    setIntegral_eq_integral_of_forall_compl_eq_zero hrzero] at hr
  have hweak := hG.pairing_eq X hXc
  rw [hl, hr] at hweak
  have hlcancel : (∫ z in Ψ.source, orthonormalParamDensity g Ψ b z •
      g.inner (Ψ z) (G (Ψ z)) (X (Ψ z)) ∂volume) =
      ∫ z in Ψ.source,
        g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w) * φ z ∂volume := by
    apply setIntegral_congr_fun Ψ.open_source.measurableSet
    intro z hz
    dsimp only
    rw [hXval z hz, map_smul, smul_eq_mul, smul_eq_mul]
    have hn : orthonormalParamDensity g Ψ b z ≠ 0 :=
      (orthonormalParamDensity_pos g Ψ₁ b hz).ne'
    field_simp [hn]
  have hrcancel : (∫ z in Ψ.source, orthonormalParamDensity g Ψ b z •
      (u (Ψ z) * divergenceG g X (Ψ z)) ∂volume) =
      ∫ z in Ψ.source, u (Ψ z) * fderiv ℝ φ z w ∂volume := by
    apply setIntegral_congr_fun Ψ.open_source.measurableSet
    intro z hz
    dsimp only
    rw [divergenceG_parametric_density_weight g Ψ b hφ w X hXval hz, smul_eq_mul]
    have hn : orthonormalParamDensity g Ψ b z ≠ 0 :=
      (orthonormalParamDensity_pos g Ψ₁ b hz).ne'
    field_simp [hn]
  rwa [hlcancel, hrcancel] at hweak

omit [I.Boundaryless] in
/-- The retained coordinate gradient component is locally integrable on the
actual source; compact cutoff testing supplies its measurability as well. -/
theorem HasWeakRiemannianGradLp.locallyIntegrableOn_parametric_gradient
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (w : E) :
    LocallyIntegrableOn (fun z =>
      g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w)) Ψ.source volume := by
  classical
  borelize E
  rw [locallyIntegrableOn_iff Ψ.open_source.isLocallyClosed]
  intro K hKs hK
  obtain ⟨φ, hφ, hcφ, hsφ, _, hφone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := 𝓘(ℝ, E)) hK Ψ.open_source hKs
  let b := stdOrthonormalBasis ℝ E
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨X, hXc, _, hXval, _⟩ := exists_compact_parametric_vector_test g Ψ b
    (contMDiff_iff_contDiff.mp hφ) hcφ hsφ w
  have hi := (hG.pairing_integrable_of_hasCompactSupport hGn X hXc).integrableOn
    (s := Ψ '' K)
  have hj := (integrableOn_image_param_orthonormal_iff g Ψ₁ b
    (fun x => g.inner x (G x) (X x)) hK.measurableSet hKs
      hi.aestronglyMeasurable).mp hi
  apply hj.congr
  exact ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
    dsimp only
    change orthonormalParamDensity g Ψ b z • g.inner (Ψ z) (G (Ψ z)) (X (Ψ z)) =
      g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w)
    rw [hXval z (hKs hz), map_smul, smul_eq_mul, smul_eq_mul,
      hφone.self_of_nhdsSet hz]
    have hn : orthonormalParamDensity g Ψ b z ≠ 0 :=
      (orthonormalParamDensity_pos g Ψ₁ b (hKs hz)).ne'
    simp only [Pi.one_apply, one_div]
    rw [mul_inv_cancel_left₀ hn]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual coordinate partial is the retained intrinsic gradient paired
with the corresponding differential of the actual parametrization. -/
theorem HasWeakRiemannianGradLp.hasWeakPartialDeriv_parametric
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : LocallyIntegrable u (riemannianVolumeMeasure I M g))
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun z => g.inner (Ψ z) (G (Ψ z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z (EuclideanSpace.single i 1)))
      (fun z => u (Ψ z)) Ψ.source := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := WithLp.measurableSpace 2 _
  have : BorelSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  intro φ hφ hcφ hsφ
  have h := hG.parametric_pairing_of_hasCompactSupport hu hGn Ψ hφ hcφ hsφ
    (EuclideanSpace.single i 1)
  dsimp only at h ⊢
  exact (neg_eq_iff_eq_neg.mpr h).symm

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
