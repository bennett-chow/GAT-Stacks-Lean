/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherEndomorphism
import RicciFlow.Analysis.Parabolic.MixedBochnerDissipation
import RicciFlow.Analysis.Heat.Evolving.KernelSpaceTime
/-! # Actual polarized canonical heat-score defects

EntropyRevision iteration136 prop:polarized-score-potentials. Genuine product
L1 and Fubini justify polarization of the actual mixed Hessian and metric
derivative density. Its full Fisher endomorphism identity holds without a
curvature sign; super-Ricci makes the symmetric bilinear defect nonnegative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual mixed Hessian and super-Ricci production for the canonical heat maps. -/
def canonicalHeatScoreMixedDissipation (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v w : TangentSpace I x) : ℝ → M → ℝ :=
  mixedHeatBochnerDissipation g s t (canonicalHeatScore g K s t x v)
    (canonicalHeatScore g K s t x w)

/-- Actual signed mixed weighted defect, using the same supplied kernel. -/
def canonicalHeatScoreMixedDefect (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  ∫ r in s..t, (r-s) * kernelEvolution g K r
    (canonicalHeatScoreMixedDissipation g K s t x v w r) t x

/-- The actual diagonal is precisely the earlier scalar defect. -/
theorem canonicalHeatScoreMixedDefect_self (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x v v = canonicalHeatScoreDefect g K s t x v := rfl

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK hg has hst htb

/-- Actual mixed production is smooth through both physical time endpoints. -/
theorem canonicalHeatScoreMixedDissipation_contMDiffOn (x : M) (v w : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (canonicalHeatScoreMixedDissipation g K s t x v w))
      (Icc s t ×ˢ univ) :=
  mixedHeatBochnerDissipation_contMDiffOn g hst
    (hg.contMDiffOn.mono (fun _ hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (canonicalHeatScore_contMDiffOn hK has hst htb x v)
    (canonicalHeatScore_contMDiffOn hK has hst htb x w)

/-- Genuine absolute product-space integrability for the actual mixed defect.
The reference volume is dg_s and its density is the actual K times volume ratio. -/
theorem canonicalHeatScoreMixedDefect_spaceTime_integrable (x : M)
    (v w : TangentSpace I x) :
    Integrable (fun p : ℝ × M => conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
      ((p.1-s) * canonicalHeatScoreMixedDissipation g K s t x v w p.1 p.2))
      ((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) := by
  apply conjugateKernel_spaceTime_integrable hK has hst htb hg (g s) x
    (fun r y => (r-s) * canonicalHeatScoreMixedDissipation g K s t x v w r y)
  exact ((continuousOn_fst.sub continuousOn_const).mul
    (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn)

/-- Actual Fubini, with no mixed-integrability assumption and no second kernel. -/
theorem canonicalHeatScoreMixedDefect_eq_spaceTime (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x v w =
      ∫ p : ℝ × M, conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
        ((p.1-s) * canonicalHeatScoreMixedDissipation g K s t x v w p.1 p.2)
        ∂((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) := by
  rw [conjugateKernel_spaceTime_integral hK has hst htb hg (g s) x
    (fun r y => (r-s) * canonicalHeatScoreMixedDissipation g K s t x v w r y)
    ((continuousOn_fst.sub continuousOn_const).mul
      (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn)]
  apply intervalIntegral.integral_congr_Ioo_of_le hst.le
  intro r hr
  dsimp only
  rw [integral_const_mul,
    hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]

/-- The signed mixed time integrand is genuinely interval integrable. -/
theorem canonicalHeatScoreMixedDefect_intervalIntegrable (x : M) (v w : TangentSpace I x) :
    IntervalIntegrable (fun r => (r-s) * kernelEvolution g K r
      (canonicalHeatScoreMixedDissipation g K s t x v w r) t x) volume s t := by
  have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    (canonicalHeatScoreMixedDissipation g K s t x v w)
    (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn
  have hi := ((continuousOn_id.sub (continuousOn_const (c := s))).mul hc).intervalIntegrable_of_Icc
    (μ := volume) hst.le
  apply hi.congr_uIoo
  intro r hr
  rw [uIoo_of_le hst.le] at hr
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]

private theorem canonicalHeatScoreMixedDissipation_polarize (x : M)
    (v w : TangentSpace I x) {r : ℝ} (hr : r ∈ Icc s t) (y : M) :
    heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v+w)) r y -
      heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r y -
        heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r y =
          2 * canonicalHeatScoreMixedDissipation g K s t x v w r y := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hg' := hg.contMDiffOn.mono (t := Icc s t ×ˢ univ)
    (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)
  have ht := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (f := fun q y => (g q).inner y) (hg' (r,y) ⟨hr,mem_univ y⟩) (mem_univ y)
  have hp := heatBochnerDissipation_polarize g (uniqueDiffOn_Icc hst r hr) y
    (ht.differentiableWithinAt (by simp))
    (canonicalHeatScore_slice_contMDiff hK has hst htb x v hr)
    (canonicalHeatScore_slice_contMDiff hK has hst htb x w hr)
  have he : heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v+w)) r y =
      heatBochnerDissipation g s t
        (canonicalHeatScore g K s t x v + canonicalHeatScore g K s t x w) r y := by
    simp only [heatBochnerDissipation, canonicalHeatScore_add hK has hst htb x v w hr,
      Pi.add_apply]
  rw [he]
  exact hp

/-- Actual mixed integral is the polarization of actual diagonal integrals. -/
theorem canonicalHeatScoreMixedDefect_polarize (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x v w =
      (canonicalHeatScoreDefect g K s t x (v+w) - canonicalHeatScoreDefect g K s t x v -
        canonicalHeatScoreDefect g K s t x w) / 2 := by
  have hpoint (r : ℝ) (hr : r ∈ Ioo s t) :
      (r-s) * kernelEvolution g K r
        (canonicalHeatScoreMixedDissipation g K s t x v w r) t x =
        ((r-s) * kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v+w)) r) t x -
        (r-s) * kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x -
        (r-s) * kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r) t x) / 2 := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    have hi (η : TangentSpace I x) :
        Integrable (heatBochnerDissipation g s t (canonicalHeatScore g K s t x η) r)
          (conjugateKernelMeasure g K t x r) := by
      have hc :=
        (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x η η).continuousOn
      exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨⟨hr.1.le,hr.2.le⟩,mem_univ y⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]
    have he : canonicalHeatScoreMixedDissipation g K s t x v w r = fun y =>
        (heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v+w)) r y -
          heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r y -
            heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r y) / 2 := by
      funext y
      linarith only [canonicalHeatScoreMixedDissipation_polarize hK hg has hst htb x v w
        ⟨hr.1.le,hr.2.le⟩ y]
    have hi1 := integral_sub ((hi (v+w)).sub (hi v)) (hi w)
    simp only [Pi.sub_apply] at hi1
    rw [he, integral_div, hi1, integral_sub (hi (v+w)) (hi v)]
    ring
  unfold canonicalHeatScoreMixedDefect
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le hpoint,
    intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((canonicalHeatScoreDefect_intervalIntegrable hK hg has hst htb x (v+w)).sub
        (canonicalHeatScoreDefect_intervalIntegrable hK hg has hst htb x v))
      (canonicalHeatScoreDefect_intervalIntegrable hK hg has hst htb x w),
    intervalIntegral.integral_sub
      (canonicalHeatScoreDefect_intervalIntegrable hK hg has hst htb x (v+w))
      (canonicalHeatScoreDefect_intervalIntegrable hK hg has hst htb x v)]
  rfl

/-- Exact mixed identity with the actual full terminal gradient Gram form. -/
theorem canonicalHeatScoreMixedDefect_eq (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x v w = (t-s) *
      (kernelFisherForm hK has hst htb x v w -
        (g t).inner x (kernelFisherEndomorphism hK has hst htb x v)
          (kernelFisherEndomorphism hK has hst htb x w)) := by
  rw [canonicalHeatScoreMixedDefect_polarize hK hg has hst htb]
  simp only [canonicalHeatScoreDefect_eq hK hg has hst htb, canonicalHeatScoreGram,
    canonicalHeatScore_gradient_eq_endomorphism hK has hst htb,
    map_add, add_apply, LinearMap.add_apply]
  rw [kernelFisherForm_symm hK has hst htb x w v,
    (g t).symm x (kernelFisherEndomorphism hK has hst htb x w)
      (kernelFisherEndomorphism hK has hst htb x v)]
  ring

/-- The full endomorphism square occurs before any subspace restriction. -/
theorem canonicalHeatScoreMixedDefect_eq_endomorphism (x : M) (v w : TangentSpace I x) :
    let A := kernelFisherEndomorphism hK has hst htb x
    canonicalHeatScoreMixedDefect g K s t x v w = (t-s) * (g t).inner x v ((A-A.comp A) w) := by
  dsimp only
  rw [canonicalHeatScoreMixedDefect_eq hK hg has hst htb,
    kernelFisherEndomorphism_square_pairing hK has hst htb]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  simp only [kernelFisherEndomorphism_pairing hK has hst htb]

/-- The actual mixed defect is symmetric. -/
theorem canonicalHeatScoreMixedDefect_symm (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x v w = canonicalHeatScoreMixedDefect g K s t x w v := by
  rw [canonicalHeatScoreMixedDefect_eq hK hg has hst htb,
    canonicalHeatScoreMixedDefect_eq hK hg has hst htb,
    kernelFisherForm_symm hK has hst htb, (g t).symm]
/-- The actual mixed integral is additive in its first frozen vector. -/
theorem canonicalHeatScoreMixedDefect_add_left (x : M) (u v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x (u+v) w =
      canonicalHeatScoreMixedDefect g K s t x u w +
        canonicalHeatScoreMixedDefect g K s t x v w := by
  simp only [canonicalHeatScoreMixedDefect_eq hK hg has hst htb, map_add,
    LinearMap.add_apply, add_apply]
  ring

/-- The actual mixed integral respects real scaling in its first frozen vector. -/
theorem canonicalHeatScoreMixedDefect_smul_left (x : M) (v w : TangentSpace I x) (c : ℝ) :
    canonicalHeatScoreMixedDefect g K s t x (c • v) w =
      c * canonicalHeatScoreMixedDefect g K s t x v w := by
  simp only [canonicalHeatScoreMixedDefect_eq hK hg has hst htb, map_smul,
    LinearMap.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- The actual mixed integral is additive in its second frozen vector. -/
theorem canonicalHeatScoreMixedDefect_add_right (x : M) (u v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefect g K s t x u (v+w) =
      canonicalHeatScoreMixedDefect g K s t x u v +
        canonicalHeatScoreMixedDefect g K s t x u w := by
  simp only [canonicalHeatScoreMixedDefect_eq hK hg has hst htb, map_add]
  ring

/-- The actual mixed integral respects real scaling in its second frozen vector. -/
theorem canonicalHeatScoreMixedDefect_smul_right (x : M) (v w : TangentSpace I x) (c : ℝ) :
    canonicalHeatScoreMixedDefect g K s t x v (c • w) =
      c * canonicalHeatScoreMixedDefect g K s t x v w := by
  simp only [canonicalHeatScoreMixedDefect_eq hK hg has hst htb, map_smul, smul_eq_mul]
  ring

/-- Under super-Ricci, the actual symmetric bilinear defect is positive semidefinite. -/
theorem canonicalHeatScoreMixedDefect_nonneg
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) : 0 ≤ canonicalHeatScoreMixedDefect g K s t x v v := by
  rw [canonicalHeatScoreMixedDefect_eq hK hg has hst htb]
  have h := (kernelFisherEndomorphism_bounds hK has hst htb hg hSR x v).2.1
  rw [kernelFisherEndomorphism_pairing hK has hst htb x v v] at h
  exact mul_nonneg (sub_pos.mpr hst).le (sub_nonneg.mpr h)
/-- The actual mixed integral as a bundled bilinear form. -/
def canonicalHeatScoreMixedDefectForm (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) where
  toFun v := {
    toFun := canonicalHeatScoreMixedDefect g K s t x v
    map_add' := canonicalHeatScoreMixedDefect_add_right hK hg has hst htb x v
    map_smul' := fun c w => by
      simpa only [smul_eq_mul, RingHom.id_apply] using
        canonicalHeatScoreMixedDefect_smul_right hK hg has hst htb x v w c }
  map_add' u v := by
    ext w
    exact canonicalHeatScoreMixedDefect_add_left hK hg has hst htb x u v w
  map_smul' c v := by
    ext w
    exact canonicalHeatScoreMixedDefect_smul_left hK hg has hst htb x v w c

/-- The bundled form evaluates to the actual iterated integral. -/
@[simp] theorem canonicalHeatScoreMixedDefectForm_apply (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedDefectForm hK hg has hst htb x v w =
      canonicalHeatScoreMixedDefect g K s t x v w := rfl
end RicciFlow.Bamler.Score
