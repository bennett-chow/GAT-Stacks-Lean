/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeakAdjointPairing
import RicciFlow.Analysis.Integration.Measure.MovingTest

/-! # Retained cutoff mass at a singular terminal pole -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weak adjoint pairing extends to a singular terminal Dirac pole against the
same continuous compact cutoff. The density need not be defined continuously
at the pole, and no mass normalization is imposed. -/
theorem integral_mul_ge_exp_of_weak_heat_subsolution_pole
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a T c : ℝ} (haT : a < T)
    (hcarrier : Icc a T ⊆ D.carrier) (hregular : Ioo a T ⊆ D.regular)
    {h u : ℝ → M → ℝ} (p : M)
    (hh : ContinuousOn (Function.uncurry h) (Icc a T ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Ico a T ×ˢ univ))
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a T ×ˢ univ))
    (hrange : ∀ t ∈ Icc a T, ∀ x, h t x ∈ Icc (0 : ℝ) 1)
    (hu0 : ∀ t ∈ Ico a T, ∀ x, 0 ≤ u t x)
    (hui : ∀ t ∈ Ico a T, Integrable (u t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)))
    (hum : ∀ t ∈ Ico a T, (∫ x, u t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 1)
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ Icc a T, ∀ x ∉ K, h t x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo a T ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (hadjoint : ∀ t ∈ Ioo a T, ∀ x, 0 ≤ heatAdjoint g u t x)
    (hpole : ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, u t x * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[Ico a T] T) (𝓝 (φ p))) :
    Tendsto (fun t => ∫ x, u t x * h t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[Ico a T] T) (𝓝 (h T p)) ∧
    Real.exp (-c * (T - a)) * h T p ≤ ∫ x, h a x * u a x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g a) := by
  let μ := fun t => riemannianVolumeMeasure (I := I) (M := M) (g t)
  have hTcont : Continuous (h T) := hh.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨⟨haT.le, le_rfl⟩, mem_univ x⟩)
  have hTcompact : HasCompactSupport (h T) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra hn; exact hx (hz T ⟨haT.le, le_rfl⟩ x hn)) hK.isClosed)
  have hlim := RicciFlow.Analysis.Integration.Measure.tendsto_integral_density_mul_continuous_cutoff
    (q := T) (S := Icc a T) ⟨haT.le, le_rfl⟩
    (nhdsWithin_mono _ Ico_subset_Icc_self) hK μ u h hh hz hrange
    ((show ∀ᶠ t in 𝓝[Ico a T] T, t ∈ Ico a T from self_mem_nhdsWithin).mono (fun t ht =>
      ⟨hui t ht, Eventually.of_forall (hu0 t ht), hum t ht⟩))
    (hpole (h T) hTcont hTcompact)
  refine ⟨hlim, ?_⟩
  have hbound {t : ℝ} (ht : t ∈ Ioo a T) :
      (∫ x, u t x * h t x ∂μ t) ≤
        Real.exp (c * (t - a)) * ∫ x, h a x * u a x ∂μ a := by
    have hi : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2.le
    have hj : Ioo a t ⊆ Ioo a T := Ioo_subset_Ioo_right ht.2.le
    have hicu : Icc a t ⊆ Ico a T := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hcomp := integral_mul_le_exp_of_weak_heat_subsolution hg ht.1
      (hi.trans hcarrier) (hj.trans hregular)
      (hh.mono (Set.prod_mono hi Subset.rfl))
      (huc.mono (Set.prod_mono hicu Subset.rfl))
      (hus.mono (Set.prod_mono hj Subset.rfl))
      (fun r hr x => (hrange r (hi (Ioo_subset_Icc_self hr)) x).1)
      (fun r hr x => hu0 r (hicu (Ioo_subset_Icc_self hr)) x)
      hK (fun r hr => hz r (hi hr))
      (fun ζ hs hc hsupport hn => hweak ζ hs hc
        (hsupport.trans (Set.prod_mono hj Subset.rfl)) hn)
      (fun r hr => hadjoint r (hj hr))
      (show a ∈ Icc a t from ⟨le_rfl, ht.1.le⟩)
      (show t ∈ Icc a t from ⟨ht.1.le, le_rfl⟩) ht.1.le
    simpa only [mul_comm (h t _)] using hcomp
  let : NeBot (𝓝[Ico a T] T) := by
    rw [nhdsWithin_Ico_eq_nhdsLT haT]
    infer_instance
  have hrhs : Tendsto (fun t => Real.exp (c * (t - a)) *
      ∫ x, h a x * u a x ∂μ a) (𝓝[Ico a T] T)
      (𝓝 (Real.exp (c * (T - a)) * ∫ x, h a x * u a x ∂μ a)) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hlim hrhs (by
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds haT).filter_mono nhdsWithin_le_nhds]
      with t ht hta
    exact hbound ⟨hta, ht.2⟩)
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * (T - a))).le
  have he : Real.exp (-c * (T - a)) * Real.exp (c * (T - a)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  simpa only [← mul_assoc, he, one_mul] using hmul

end RicciFlow.Analysis.Parabolic
