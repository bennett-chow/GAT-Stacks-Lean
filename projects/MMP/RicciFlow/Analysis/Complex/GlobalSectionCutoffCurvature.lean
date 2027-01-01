/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CompactFormDomination
import RicciFlow.Analysis.Complex.ConvexHermitianCutoffs
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature
import RicciFlow.Analysis.Complex.MixedLogarithmicMassBound

/-!
# Uniform curvature of the original global section cutoff

The native curvature construction and compact domination produce the constant.
The same section is a local frame off its zero set; the actual cutoff vanishes
near every zero. Neither a curvature bound nor a frame law is an input to the
public theorem.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianSectionCapacity ConvexHermitianCutoffs
open ComplexManifold.PotentialCurrent
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open HermitianCurvatureGeometry HermitianCurvatureCandidates
open scoped Manifold ContDiff Topology
universe uE uM uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

namespace GlobalSectionCutoffCurvature

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] in
private theorem profile_zero_germ (h : LineMetric (E := E) (V := V))
    (σ : HolSection (E := E) (V := V)) (C : ℝ) (k : ℕ) {x : M}
    (hz : normSquare h σ x = 0) : profile h σ C k =ᶠ[𝓝 x] 0 := by
  have hx : normSquare h σ x < Real.exp (C - ((k : ℝ) + 1)) := by
    rw [hz]; exact Real.exp_pos _
  filter_upwards [(contMDiff_normSquare h σ).continuous.continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  change profile h σ C k y = 0
  by_contra hn
  have ht := tsupport_profile h σ C k (subset_closure hn)
  exact (not_le_of_gt hy) ht

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
private theorem profile_lower_of_frameLaw
    (h : LineMetric (E := E) (V := V)) (σ : HolSection (E := E) (V := V))
    (R : Form E M 2) (hR : FrameLaw h R)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x v, R x ![v, J x v] ≤ c * g.inner x v v)
    (C : ℝ) (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    -(c / ((k : ℝ) + 1)) * g.inner x v v ≤
      manifoldDdc J (profile h σ C k) (contMDiff_profile h σ C k) x ![v, J x v] := by
  rw [manifoldDdc_eq_localDdc]
  by_cases hz : normSquare h σ x = 0
  · rw [localDdc_congr (profile_zero_germ h σ C k hz)]
    change -(c / ((k : ℝ) + 1)) * g.inner x v v ≤
      localDdc (fun _ : M => (0 : ℝ)) x v (J x v)
    rw [localDdc_const]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (metric_inner_self_nonneg g x v)
  · let U := regular σ
    have hU : IsOpen U := isOpen_regular h σ
    have hx : x ∈ U := (normSquare_eq_zero h σ x).not.mp hz
    let ell := fun y => Real.log (normSquare h σ y) - C
    have hell : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ell U := by
      intro y hy
      have hn : normSquare h σ y ≠ 0 := (normSquare_eq_zero h σ y).not.mpr hy
      have hlog := (Real.contDiffAt_log.mpr hn).comp_contMDiffAt (contMDiff_normSquare h σ y)
      exact (hlog.sub_const C).contMDiffWithinAt
    have hcurv := curvature_localDdc_of_frame h R hR hU σ σ.contMDiff.contMDiffOn
      (fun _ hy => hy) hx v (J x v)
    change R x ![v, J x v] = localDdc (fun y => -Real.log (normSquare h σ y)) x v
      (J x v) at hcurv
    rw [localDdc_neg] at hcurv
    have hellval : localDdc ell x v (J x v) = -R x ![v, J x v] := by
      have he := localDdc_add_const (fun y => Real.log (normSquare h σ y)) (-C) x v
        (J x v)
      change localDdc (fun y => Real.log (normSquare h σ y) - C) x v (J x v) = _
      rw [show (fun y => Real.log (normSquare h σ y) - C) =
        (fun y => Real.log (normSquare h σ y) + -C) from rfl, he]
      linarith
    have hprofile : profile h σ C k =ᶠ[𝓝 x]
        (fun y => Analysis.ConvexLogCutoff.cutoff k (ell y)) := by
      filter_upwards [(contMDiff_normSquare h σ).continuous.continuousAt.eventually_ne hz]
        with y hy
      simp only [profile, ite_eq_right hy, ell]
    rw [localDdc_congr hprofile]
    let L := modelIso E
    let e := linearChart L x
    have he := isStandardChartFor_linearChart L x
    have hxe : x ∈ e.source := mem_linearChart_source L x
    let W := e.target ∩ e.symm ⁻¹' U
    have hW : IsOpen W := e.isOpen_inter_preimage_symm hU
    have hxW : e x ∈ W := ⟨e.map_source hxe, by
      simpa only [mem_preimage, e.left_inv hxe] using hx⟩
    have hJ : L (J x v) = complexJ (Module.finrank ℂ E) (L v) := by
      let vE : E := v
      have ht : ((J x v : TangentSpace 𝓘(ℝ, E) x) : E) = Complex.I • vE :=
        FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) (N := M) x vE
      have hl : L (Complex.I • vE) = Complex.I • L vE := map_smul L Complex.I vE
      exact (congrArg (fun q : E => L q) ht).trans hl
    have hchain := MixedLogMass.ddC_scalar_comp_diagonal hW
      (contDiffOn_comp_symm_of_standardChart he hell)
      (Analysis.ConvexLogCutoff.cutoff_spec k).1 hxW (L v)
    have hvalue : ell (e.symm (e x)) = ell x := congrArg ell (e.left_inv hxe)
    have hsecond := mul_nonneg
      ((Analysis.ConvexLogCutoff.cutoff_spec k).2.2.2.2.2 (ell x))
      (add_nonneg (sq_nonneg (fderiv ℝ (fun z => ell (e.symm z)) (e x) (L v)))
        (sq_nonneg (fderiv ℝ (fun z => ell (e.symm z)) (e x)
          (complexJ (Module.finrank ℂ E) (L v)))))
    have hd := (Analysis.ConvexLogCutoff.cutoff_spec k).2.2.2.2.1 (ell x)
    have hfirst := mul_le_mul_of_nonneg_left (hb x v) hd.1
    have hcoef := mul_le_mul_of_nonneg_right hd.2
      (mul_nonneg hc (metric_inner_self_nonneg g x v))
    have hdiv : (1 / ((k : ℝ) + 1)) * (c * g.inner x v v) =
        (c / ((k : ℝ) + 1)) * g.inner x v v := by ring
    rw [hdiv] at hcoef
    change -(c / ((k : ℝ) + 1)) * g.inner x v v ≤
      ddC (fun z => Analysis.ConvexLogCutoff.cutoff k (ell (e.symm z))) (e x)
        ![L v, L (J x v)]
    rw [hJ, hchain, hvalue]
    have hellval' : ddC (fun z => ell (e.symm z)) (e x)
        ![L v, complexJ (Module.finrank ℂ E) (L v)] = -R x ![v, J x v] := by
      change ddC (fun z => ell (e.symm z)) (e x) ![L v, L (J x v)] = _ at hellval
      rwa [hJ] at hellval
    rw [hellval']
    nlinarith

variable [CompactSpace M]

/-- A compact native Hermitian line metric supplies one curvature constant
before every actual holomorphic section, normalization and cutoff index. -/
theorem exists_uniform_profile_curvature
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) :
    ∃ c : ℝ, And (0 < c)
      (∀ (σ : HolSection (E := E) (V := V)) (C : ℝ) (k : ℕ),
        IsSemipositive11
          (manifoldDdc J (profile h σ C k) (contMDiff_profile h σ C k) +
            (c / ((k : ℝ) + 1)) • canonicalFundamentalForm g)) := by
  obtain ⟨R, hR, _⟩ := canonical_contract (E := E) (F := ℂ) (V := V) (by simp) h hh
  obtain ⟨c, hc, _, hbound⟩ :=
    CompactFormDomination.exists_uniform_real11_domination g hg R hR.2.2
  have hb (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      R x ![v, J x v] ≤ c * g.inner x v v := by
    have ht := hbound.2 x v
    simp only [DifferentialForm.sub_apply, DifferentialForm.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, canonicalFundamentalForm_apply g hg, hg] at ht
    linarith
  refine ⟨c, hc, fun σ C k => ⟨?_, ?_⟩⟩
  · intro x v w
    have hf := contMDiff_profile h σ C k
    change manifoldDdc J (profile h σ C k) hf x ![J x v, J x w] +
        (c / ((k : ℝ) + 1)) * canonicalFundamentalForm g x ![J x v, J x w] =
      manifoldDdc J (profile h σ C k) hf x ![v, w] +
        (c / ((k : ℝ) + 1)) * canonicalFundamentalForm g x ![v, w]
    rw [manifoldDdc_eq_localDdc, manifoldDdc_eq_localDdc,
      localDdc_canonicalJ isOpen_univ hf.contMDiffOn (mem_univ x),
      canonicalFundamentalForm_apply g hg, canonicalFundamentalForm_apply g hg]
    rw [hg x (J x v) w]
  · intro x v
    have ht := profile_lower_of_frameLaw h σ R hR.1 g hc.le hb C k x v
    change 0 ≤ manifoldDdc J (profile h σ C k) (contMDiff_profile h σ C k) x ![v, J x v] +
      (c / ((k : ℝ) + 1)) * canonicalFundamentalForm g x ![v, J x v]
    rw [canonicalFundamentalForm_apply g hg, hg]
    linarith

end GlobalSectionCutoffCurvature
