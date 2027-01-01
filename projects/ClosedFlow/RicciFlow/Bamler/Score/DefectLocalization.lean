/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherFrame
import RicciFlow.Analysis.Integration.Measure.MovingVolumeSpaceTime
import RicciFlow.Analysis.Parabolic.BochnerDissipationBounds
/-! # Actual localized Hessian defects

EntropyRevision iteration136 cor:score-defect-localization. Genuine moving
volume L1 and Fubini precede the product-space comparison with the actual
weighted canonical defect. All time, scale and kernel lower-bound constants
remain explicit. A fixed-flow positive minimum is not a sequence-uniform law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual squared Hessian norm of a canonical frozen-score heat potential. -/
def canonicalHeatScoreHessianNormSq (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) (r : ℝ) (y : M) : ℝ :=
  normSq0S (g r) y 2 (hessTensorAt (g r) (canonicalHeatScore g K s t x v r) y)

/-- The actual unweighted localized Hessian integral against the moving volume. -/
def canonicalHeatScoreLocalizedHessian (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x)
    (C : Set ℝ) (Ω : Set M) : ℝ :=
  ∫ r in C, ∫ y in Ω, canonicalHeatScoreHessianNormSq g K s t x v r y
    ∂riemannianVolumeMeasure I M (g r)

omit [I.Boundaryless] in
/-- Squared actual Hessian norms are pointwise nonnegative. -/
theorem canonicalHeatScoreHessianNormSq_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) (r : ℝ) (y : M) :
    0 ≤ canonicalHeatScoreHessianNormSq g K s t x v r y := normSq0S_nonneg (g r) y 2 _

omit [I.Boundaryless] in
/-- The actual localized unweighted Hessian integral is nonnegative. -/
theorem canonicalHeatScoreLocalizedHessian_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x)
    (C : Set ℝ) (Ω : Set M) : 0 ≤ canonicalHeatScoreLocalizedHessian g K s t x v C Ω :=
  integral_nonneg (fun r => integral_nonneg (canonicalHeatScoreHessianNormSq_nonneg g K s t x v r))

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK hg has hst htb

/-- Actual Hessian norms are smooth through the physical endpoints. -/
theorem canonicalHeatScoreHessianNormSq_contMDiffOn (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (canonicalHeatScoreHessianNormSq g K s t x v)) (Icc s t ×ˢ univ) :=
  contMDiffOn_hessian_norm_sq g (uniqueDiffOn_Icc hst)
    (hg.contMDiffOn.mono (fun _ hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (canonicalHeatScore_contMDiffOn hK has hst htb x v)

omit hK hst [I.Boundaryless] in
private theorem referenceVolume_continuousOn {C : Set ℝ} (hC : C ⊆ Ioo s t) :
    ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity (g s) (g p.1) p.2)
      (C ×ˢ univ) := by
  have hj := continuousOn_riemannianVolumeDensity_open g (g s) isOpen_Ioo
    (hg.contMDiffOn.mono (t := Ioo s t ×ˢ univ)
      (fun _ hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
  exact hj.mono (Set.prod_mono hC Subset.rfl)

/-- The actual localized Hessian density is genuinely L1 on fixed-reference space-time. -/
theorem canonicalHeatScoreLocalizedHessian_spaceTime_integrable (x : M) (v : TangentSpace I x)
    {C : Set ℝ} (hC : IsCompact C) (hCt : C ⊆ Ioo s t) (Ω : Set M) :
    Integrable (fun p : ℝ × M => riemannianVolumeDensity (g s) (g p.1) p.2 *
      canonicalHeatScoreHessianNormSq g K s t x v p.1 p.2)
      ((volume.restrict C).prod ((riemannianVolumeMeasure I M (g s)).restrict Ω)) := by
  exact integrable_movingVolume_spaceTime g (g s) hC Ω
    (canonicalHeatScoreHessianNormSq g K s t x v)
    (referenceVolume_continuousOn hg has htb hCt)
    ((canonicalHeatScoreHessianNormSq_contMDiffOn hK hg has hst htb x v).continuousOn.mono
      (fun p hp => ⟨⟨(hCt hp.1).1.le, (hCt hp.1).2.le⟩, hp.2⟩))

/-- Genuine time integrability for the actual restricted moving-volume Hessian integral. -/
theorem canonicalHeatScoreLocalizedHessian_integrable (x : M) (v : TangentSpace I x)
    {C : Set ℝ} (hC : IsCompact C) (hCt : C ⊆ Ioo s t)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    IntegrableOn (fun r => ∫ y in Ω, canonicalHeatScoreHessianNormSq g K s t x v r y
      ∂riemannianVolumeMeasure I M (g r)) C volume :=
  integrable_movingVolume_time g (g s) C hΩ _
    (canonicalHeatScoreLocalizedHessian_spaceTime_integrable hK hg has hst htb x v hC hCt Ω)

/-- The actual localized Hessian integral equals its genuine product integral. -/
theorem canonicalHeatScoreLocalizedHessian_eq_spaceTime (x : M) (v : TangentSpace I x)
    {C : Set ℝ} (hC : IsCompact C) (hCt : C ⊆ Ioo s t)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    canonicalHeatScoreLocalizedHessian g K s t x v C Ω =
      ∫ p : ℝ × M, riemannianVolumeDensity (g s) (g p.1) p.2 *
        canonicalHeatScoreHessianNormSq g K s t x v p.1 p.2
        ∂((volume.restrict C).prod ((riemannianVolumeMeasure I M (g s)).restrict Ω)) :=
  (integral_movingVolume_spaceTime g (g s) C hΩ _
    (canonicalHeatScoreLocalizedHessian_spaceTime_integrable hK hg has hst htb x v hC hCt Ω)).symm
variable (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
include hSR

/-- Localization on any compact interior time set with explicit positive
lower bounds for the time weight and the actual same kernel. -/
theorem canonicalHeatScoreLocalizedHessian_le_defect (x : M) (v : TangentSpace I x)
    {C : Set ℝ} (hC : IsCompact C) (hCt : C ⊆ Ioo s t)
    {Ω : Set M} (hΩ : MeasurableSet Ω) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hweight : ∀ r ∈ C, δ ≤ r - s)
    (hkernel : ∀ r ∈ C, ∀ y ∈ Ω, κ ≤ K x t y r) :
    canonicalHeatScoreLocalizedHessian g K s t x v C Ω ≤
      canonicalHeatScoreDefect g K s t x v / (2*δ*κ) := by
  let μ := riemannianVolumeMeasure I M (g s)
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let Q (p : ℝ × M) := conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
    ((p.1-s) * heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) p.1 p.2)
  let R (p : ℝ × M) := riemannianVolumeDensity (g s) (g p.1) p.2 *
    canonicalHeatScoreHessianNormSq g K s t x v p.1 p.2
  have hiQ : Integrable Q ((volume.restrict (Ioo s t)).prod μ) :=
    canonicalHeatScoreMixedDefect_spaceTime_integrable hK hg has hst htb x v v
  rw [Measure.restrict_prod_eq_prod_univ] at hiQ
  have hiR : Integrable R ((volume.restrict C).prod (μ.restrict Ω)) :=
    canonicalHeatScoreLocalizedHessian_spaceTime_integrable hK hg has hst htb x v hC hCt Ω
  rw [Measure.prod_restrict] at hiR
  have hsub : C ×ˢ Ω ⊆ Ioo s t ×ˢ univ := Set.prod_mono hCt (subset_univ Ω)
  have hQ0 (p : ℝ × M) (hp : p ∈ Ioo s t ×ˢ univ) : 0 ≤ Q p := by
    exact mul_nonneg
      (mul_nonneg (hK.positive p.1 t (has.trans hp.1.1.le) hp.1.2 htb x p.2).le
        (riemannianVolumeDensity_pos (g s) (g p.1) p.2).le)
      (mul_nonneg (sub_pos.mpr hp.1.1).le
        (heatBochnerDissipation_nonneg g (canonicalHeatScore g K s t x v)
          hp.1 (hSR p.1 hp.1) p.2))
  have hpoint (p : ℝ × M) (hp : p ∈ C ×ˢ Ω) : (2*δ*κ)*R p ≤ Q p := by
    have hr := hCt hp.1
    have hH := canonicalHeatScoreHessianNormSq_nonneg g K s t x v p.1 p.2
    have hD := two_hessian_norm_sq_le_heatBochnerDissipation g
      (canonicalHeatScore g K s t x v) hr (hSR p.1 hr) p.2
    change 2*canonicalHeatScoreHessianNormSq g K s t x v p.1 p.2 ≤ _ at hD
    have hK0 := (hK.positive p.1 t (has.trans hr.1.le) hr.2 htb x p.2).le
    have hw := mul_le_mul (hweight p.1 hp.1) (hkernel p.1 hp.1 p.2 hp.2)
      hκ.le (sub_pos.mpr hr.1).le
    have hh := (mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num) hH)).trans
      (mul_le_mul_of_nonneg_left hD (mul_nonneg (sub_pos.mpr hr.1).le hK0))
    have hj := mul_le_mul_of_nonneg_left hh
      (riemannianVolumeDensity_pos (g s) (g p.1) p.2).le
    dsimp only [Q, R, conjugateKernelReferenceDensity]
    convert hj using 1 <;> ring
  have hcmp := setIntegral_mono_on (hiR.const_mul (2*δ*κ))
    (IntegrableOn.mono_set hiQ hsub) (hC.measurableSet.prod hΩ) hpoint
  have hrest : (∫ p in C ×ˢ Ω, Q p ∂volume.prod μ) ≤
      ∫ p in Ioo s t ×ˢ univ, Q p ∂volume.prod μ := by
    apply setIntegral_mono_set hiQ
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
      exact hQ0 p hp
    · exact Filter.Eventually.of_forall (fun _ hp => hsub hp)
  have hprod : (2*δ*κ)*canonicalHeatScoreLocalizedHessian g K s t x v C Ω ≤
      canonicalHeatScoreDefect g K s t x v := by
    calc
      _ = ∫ p in C ×ˢ Ω, (2*δ*κ)*R p ∂volume.prod μ := by
        rw [integral_const_mul, ← Measure.prod_restrict]
        congr 1
        exact canonicalHeatScoreLocalizedHessian_eq_spaceTime hK hg has hst htb x v hC hCt hΩ
      _ ≤ ∫ p in Ioo s t ×ˢ univ, Q p ∂volume.prod μ := hcmp.trans hrest
      _ = _ := by
        rw [← Measure.restrict_prod_eq_prod_univ]
        exact (canonicalHeatScoreMixedDefect_eq_spaceTime hK hg has hst htb x v v).symm
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hδ) hκ)).mpr
  simpa only [mul_comm] using hprod

omit hst in
/-- The blueprint's interior-cylinder localization with its exact2 delta kappa denominator. -/
theorem canonicalHeatScoreLocalizedHessian_cylinder_le (x : M) (v : TangentSpace I x)
    {Ω : Set M} (hΩ : MeasurableSet Ω) {δ η κ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hκ : 0 < κ) (hgap : s + δ < t - η)
    (hkernel : ∀ r ∈ Icc (s + δ) (t - η), ∀ y ∈ Ω, κ ≤ K x t y r) :
    canonicalHeatScoreLocalizedHessian g K s t x v (Icc (s + δ) (t - η)) Ω ≤
      canonicalHeatScoreDefect g K s t x v / (2*δ*κ) := by
  have hst : s < t := by linarith
  apply canonicalHeatScoreLocalizedHessian_le_defect hK hg has hst htb hSR x v
    isCompact_Icc (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hΩ hδ hκ
  · intro r hr
    linarith [hr.1]
  · exact hkernel

/-- The exact localized Hessian/defect/Fisher chain for a unit terminal vector. -/
theorem canonicalHeatScoreLocalizedHessian_cylinder_bounds (x : M) (v : TangentSpace I x)
    (hv : (g t).inner x v v = 1) {Ω : Set M} (hΩ : MeasurableSet Ω) {δ η κ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hκ : 0 < κ) (hgap : s + δ < t - η)
    (hkernel : ∀ r ∈ Icc (s + δ) (t - η), ∀ y ∈ Ω, κ ≤ K x t y r) :
    canonicalHeatScoreLocalizedHessian g K s t x v (Icc (s + δ) (t - η)) Ω ≤
      canonicalHeatScoreDefect g K s t x v / (2*δ*κ) ∧
    canonicalHeatScoreDefect g K s t x v / (2*δ*κ) ≤
      ((t-s)*kernelFisherForm hK has hst htb x v v *
        (1 - kernelFisherForm hK has hst htb x v v)) / (2*δ*κ) := by
  refine ⟨canonicalHeatScoreLocalizedHessian_cylinder_le hK hg has htb hSR
    x v hΩ hδ hη hκ hgap hkernel, ?_⟩
  exact div_le_div_of_nonneg_right
    (canonicalHeatScore_normalized_bounds hK hg has hst htb hSR x v hv).2.2.2.2.2.2.2.2
    (mul_pos (mul_pos (by norm_num) hδ) hκ).le

/-- Near saturation localizes the actual Hessian with all scale and kernel constants retained. -/
theorem canonicalHeatScoreLocalizedHessian_near_saturation (x : M) (v : TangentSpace I x)
    (hv : (g t).inner x v v = 1) {Ω : Set M} (hΩ : MeasurableSet Ω) {δ η κ ε : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hκ : 0 < κ) (hgap : s + δ < t - η)
    (hkernel : ∀ r ∈ Icc (s + δ) (t - η), ∀ y ∈ Ω, κ ≤ K x t y r)
    (hf : 1 - ε ≤ kernelFisherForm hK has hst htb x v v) :
    canonicalHeatScoreLocalizedHessian g K s t x v (Icc (s + δ) (t - η)) Ω ≤
      ((t-s)*ε*kernelFisherForm hK has hst htb x v v) / (2*δ*κ) := by
  apply (canonicalHeatScoreLocalizedHessian_cylinder_le hK hg has htb hSR
    x v hΩ hδ hη hκ hgap hkernel).trans
  exact div_le_div_of_nonneg_right
    (canonicalHeatScore_near_saturation hK hg has hst htb hSR x v hv hf).2
    (mul_pos (mul_pos (by norm_num) hδ) hκ).le

/-- The actual localized Hessian sum has the same explicit denominator.
The unit-family version includes every orthonormal family, including the empty one. -/
theorem canonicalHeatScoreLocalizedHessian_frame_le {ι : Type*} [Fintype ι]
    (x : M) (v : ι → TangentSpace I x) (hv : ∀ i, (g t).inner x (v i) (v i) = 1)
    {Ω : Set M} (hΩ : MeasurableSet Ω) {δ η κ ε : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hκ : 0 < κ) (hgap : s + δ < t - η)
    (hkernel : ∀ r ∈ Icc (s + δ) (t - η), ∀ y ∈ Ω, κ ≤ K x t y r)
    (hε : (∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ε) :
    (∑ i, canonicalHeatScoreLocalizedHessian g K s t x (v i) (Icc (s + δ) (t - η)) Ω) ≤
      ((t-s)*ε) / (2*δ*κ) := by
  calc
    _ ≤ ∑ i, canonicalHeatScoreDefect g K s t x (v i) / (2*δ*κ) :=
      Finset.sum_le_sum (fun i _ => canonicalHeatScoreLocalizedHessian_cylinder_le
        hK hg has htb hSR x (v i) hΩ hδ hη hκ hgap hkernel)
    _ = (∑ i, canonicalHeatScoreMixedDefect g K s t x (v i) (v i)) / (2*δ*κ) := by
      rw [Finset.sum_div]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_right
      (canonicalHeatScore_frame_defect_le hK hg has hst htb hSR x v hv hε)
      (mul_pos (mul_pos (by norm_num) hδ) hκ).le

omit hg hst hSR [I.Boundaryless] in
/-- A fixed compact interior time set in one fixed flow has a positive kernel
minimum. No uniform constant for a family or degenerating sequence is asserted. -/
theorem exists_kernel_lower_bound_on_compact (x : M)
    {C : Set ℝ} (hC : IsCompact C) (hCt : C ⊆ Ioo s t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r ∈ C, ∀ y : M, κ ≤ K x t y r := by
  have hc : ContinuousOn (fun p : ℝ × M => K x t p.2 p.1) (C ×ˢ univ) :=
    (hK.smooth.contMDiff_earlier htb x).continuousOn.mono
      (fun p hp => ⟨⟨has.trans (hCt hp.1).1.le, (hCt hp.1).2⟩,hp.2⟩)
  by_cases hne : C.Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hC.prod isCompact_univ).exists_isMinOn
      (hne.prod ⟨x,mem_univ x⟩) hc
    refine ⟨K x t p.2 p.1, hK.positive p.1 t (has.trans (hCt hp.1).1.le)
      (hCt hp.1).2 htb x p.2, ?_⟩
    intro r hr y
    exact @hmin (r,y) ⟨hr,mem_univ y⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro r hr
    exact False.elim (hne ⟨r,hr⟩)

end RicciFlow.Bamler.Score
