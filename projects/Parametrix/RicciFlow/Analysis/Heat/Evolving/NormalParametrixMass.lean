/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGaussian
import RicciFlow.Geometry.Metric.Family.GaussianComparison

/-! # Uniform absolute spatial mass of every actual finite parametrix -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem parametrix_pair_continuous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {s t : ℝ} (ht : t ∈ J) (hst : s < t) :
    Continuous (fun z : M × M =>
      normalParametrix g d.coefficients d.domain d.radius N s (t, z.1, z.2)) := by
  have h := (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
    d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero).continuousOn
  exact h.comp_continuous (f := fun z : M × M => (s, t, z.1, z.2))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun z => ⟨hst, d.full_base t ht z.1⟩)

omit [I.Boundaryless] in
/-- Both spatial slices of every actual finite truncation are integrable
against any smooth Riemannian volume on the same compact manifold. -/
theorem NormalParametrixAtlas.spatial_integrable_any_volume
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {s t : ℝ} (ht : t ∈ J) (hst : s < t)
    (q : SmoothRiemannianMetric I M) (p : M) :
    Integrable (fun x => normalParametrix g d.coefficients d.domain d.radius N s (t, p, x))
      (riemannianVolumeMeasure (I := I) (M := M) q) ∧
    Integrable (fun y => normalParametrix g d.coefficients d.domain d.radius N s (t, y, p))
      (riemannianVolumeMeasure (I := I) (M := M) q) := by
  have hc := parametrix_pair_continuous b g d N ht hst
  exact ⟨(hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),
    (hc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

variable [NeZero (Module.finrank ℝ E)] [PreconnectedSpace M]

/-- One constant bounds both absolute spatial integrals for every positive
gap in the entire closed slab, even against an independently chosen volume
slice in that slab. Every finite order and the supplied potential are allowed. -/
theorem NormalParametrixAtlas.uniform_absolute_spatial_mass
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a < z) (hKJ : Icc a z ⊆ J)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a z) :
    ∃ A ≥ 1, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ r ∈ Icc a z, ∀ p : M,
      (∫ x, |normalParametrix g d.coefficients d.domain d.radius N s (t, p, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ A ∧
      (∫ y, |normalParametrix g d.coefficients d.domain d.radius N s (t, y, p)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ A := by
  obtain ⟨B, hB, hb⟩ := d.parametrix_spatial_gaussian_bound b g N hKJ
  obtain ⟨C, hC, hd⟩ := LocallySmoothOn.exists_reference_sq_distance_bound hg isCompact_Icc (g a)
  obtain ⟨A, hA, hm⟩ := LocallySmoothOn.exists_uniform_gaussian_mass_bound hg isCompact_Icc (g a)
    (show 0 < 8 * C by positivity) (sub_pos.mpr haz)
  refine ⟨max 1 (B * A), le_max_left _ _, fun s t has hst htz r hr p => ?_⟩
  have hh := sub_pos.mpr hst
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  have hgap : t - s ≤ z - a := by linarith
  have hbound (y x : M) :
      |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        B * riemannianGaussian (g a) (8 * C) (t - s) y x := by
    have he := exp_gaussian_le_of_sq_distance_bound hC (by norm_num : (0 : ℝ) < 8) hh
      (hd t ht y x)
    have hh' := (hb s t has hst htz x y).trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg hB (Real.rpow_nonneg hh.le _)))
    simpa only [riemannianGaussian, mul_assoc] using hh'
  have hmass := hm r hr (t - s) hh hgap p
  have hi := d.spatial_integrable_any_volume b g N (hKJ ht) hst (g r) p
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hcalc (f G : M → ℝ) (hf : Integrable f
      (riemannianVolumeMeasure (I := I) (M := M) (g r)))
      (hfg : ∀ x, |f x| ≤ B * G x)
      (hG : (∫⁻ x, ENNReal.ofReal (G x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ ENNReal.ofReal A) :
      (∫ x, |f x| ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ max 1 (B * A) := by
    have hl : (∫⁻ x, ENNReal.ofReal |f x|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) ≤ ENNReal.ofReal (B * A) := by
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal (B * G x)
            ∂riemannianVolumeMeasure (I := I) (M := M) (g r) :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hfg x))
        _ = ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (G x)
            ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
          simp only [ENNReal.ofReal_mul hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal A := mul_le_mul le_rfl hG bot_le bot_le
        _ = _ := (ENNReal.ofReal_mul hB).symm
    have he := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => abs_nonneg (f x))) hf.abs.aestronglyMeasurable
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans
      (by rw [ENNReal.toReal_ofReal (mul_nonneg hB hA0)]; exact le_max_right _ _)
  exact ⟨hcalc _ _ hi.1 (hbound p) hmass.1,
    hcalc _ _ hi.2 (fun y => hbound y p) hmass.2⟩

end HeatParametrix
