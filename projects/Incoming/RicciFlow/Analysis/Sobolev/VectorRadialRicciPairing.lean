/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorL2Radial
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Analysis.Sobolev.VectorAdjointForm
import DifferentialGeometry.Geometry.Curvature.RicciSharpSmooth

/-! # Actual completed Ricci pairing with native radial tests -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private theorem radial_point_unique {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w z : V) (a : ℝ)
    (ha : a ≤ ‖v‖) (hw : ‖w‖ = a) (hz : ‖z‖ = a)
    (hvw : ⟪v, w⟫_ℝ = ‖v‖ * a) (hvz : ⟪v, z⟫_ℝ = ‖v‖ * a) : w = z := by
  by_cases hv : v = 0
  · have hw0 : ‖w‖ = 0 := le_antisymm (hw.trans_le (by simpa [hv] using ha)) (norm_nonneg _)
    have hz0 : ‖z‖ = 0 := le_antisymm (hz.trans_le (by simpa [hv] using ha)) (norm_nonneg _)
    rw [norm_eq_zero.mp hw0, norm_eq_zero.mp hz0]
  · have hw' := inner_eq_norm_mul_iff_real.mp (hvw.trans (congrArg (fun b => ‖v‖ * b) hw.symm))
    have hz' := inner_eq_norm_mul_iff_real.mp (hvz.trans (congrArg (fun b => ‖v‖ * b) hz.symm))
    rw [hw] at hw'
    rw [hz] at hz'
    exact (smul_right_injective V (norm_ne_zero_iff.mpr hv)) (hw'.symm.trans hz')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem aligned_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u w : CovectorL2 g) (b : ScalarL2 g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ physicalNorm g u x)
    (hw : Aligned g (physicalNorm g) u w b) :
    covectorCoordinates g c hc w = radialLp (covectorCoordinates g c hc u) b 0 := by
  let μ := riemannianVolumeMeasure I M g
  let A := covectorCoordinates g c hc
  have hwb : ∀ᵐ x ∂μ, ‖A w x‖ = b x := by
    have h := covectorCoordinates_physicalNorm g c hc w
    rw [hw.1] at h
    exact h
  have hub : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ ‖A u x‖ := by
    filter_upwards [hb, covectorCoordinates_physicalNorm g c hc u] with x hx hn
    simpa only [← hn] using hx
  let f := fun x => physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ
  have hip : Integrable (fun x => physicalNorm g u x * b x) μ := by
    simpa only [Real.inner_apply, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (physicalNorm g u) b
  have hif : Integrable f μ := hip.sub (L2.integrable_inner (𝕜 := ℝ) (A u) (A w))
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards [hwb, covectorCoordinates_physicalNorm g c hc u] with x hwx hux
    have hle := real_inner_le_norm (A u x) (A w x)
    change 0 ≤ physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ
    rw [hux, hwx] at hle
    linarith
  have hz : (∫ x, f x ∂μ) = 0 := by
    rw [show (∫ x, f x ∂μ) = (∫ x, physicalNorm g u x * b x ∂μ) -
      ∫ x, ⟪A u x, A w x⟫_ℝ ∂μ from
      integral_sub hip (L2.integrable_inner (𝕜 := ℝ) (A u) (A w))]
    have he : (∫ x, physicalNorm g u x * b x ∂μ) = ⟪physicalNorm g u, b⟫_ℝ := by
      rw [L2.inner_def]
      simp only [Real.inner_apply, mul_comm, μ]
    rw [he, ← L2.inner_def, covectorCoordinates_inner g c hc, hw.2, sub_self]
  have he := (integral_eq_zero_iff_of_nonneg_ae hf hif).mp hz
  have hr := radialLp_norm_inner (A u) b hub
  apply Lp.ext
  filter_upwards [he, hwb, hub, hr, covectorCoordinates_physicalNorm g c hc u]
    with x hx hwx hbx hrx hux
  apply radial_point_unique (A u x) (A w x) (radialLp (A u) b 0 x) (b x)
    hbx.2 hwx hrx.1 _ hrx.2
  change physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ = 0 at hx
  rw [← hux] at hx
  linarith

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def ricciCoreField (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Core (I := I) (M := M) := by
  let R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => ricciSharp g x (X.val x), (ricciSharp_contMDiff g).clm_bundle_apply X.val.contMDiff⟩
  refine ⟨R, ?_⟩
  change IsCompact (closure {x : M | ricciSharp g x (X.val x) ≠ 0})
  apply (compactlySupportedSmoothTangentSections_support X).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  rw [hz]
  exact (ricciSharp g x).map_zero

private theorem ricci_core_riesz (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (X : Core (I := I) (M := M)) (w : TensorL2 1 0 g) :
    vectorL2RicciForm g hR (compactTangentTensorEquiv g X : TensorL2 1 0 g) w =
      ⟪(compactTangentTensorEquiv g (ricciCoreField g X) : TensorL2 1 0 g), w⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  rw [(vectorL2RicciForm_core g hR X Y).2, inner_reconstructVectorField]
  simp only [compactTangentTensorEquiv_apply]
  erw [reconstructVectorField_vectorCoreToTensor, reconstructVectorField_vectorCoreToTensor]
  apply integral_congr_ae
  filter_upwards with x
  exact (inner_ricciSharp g x (X.val x) (Y.val x)).symm

private theorem aligned_inner_integral (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u w z : CovectorL2 g) (b : ScalarL2 g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ physicalNorm g u x)
    (hw : Aligned g (physicalNorm g) u w b) :
    let A := covectorCoordinates g c hc
    Integrable (fun x => (b x / physicalNorm g u x) * ⟪A z x, A u x⟫_ℝ)
      (riemannianVolumeMeasure I M g) ∧
    ⟪z, w⟫_ℝ = ∫ x, (b x / physicalNorm g u x) * ⟪A z x, A u x⟫_ℝ
      ∂riemannianVolumeMeasure I M g := by
  intro A
  have hwc := aligned_coordinates g c hc u w b hb hw
  have hr : A w =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (b x / Real.sqrt (‖A u x‖ ^ 2 + (0 : ℝ) ^ 2)) • A u x) := by
    change covectorCoordinates g c hc w =ᵐ[riemannianVolumeMeasure I M g] _
    rw [hwc]
    exact MemLp.coeFn_toLp _
  have hp : (fun x => ⟪A z x, A w x⟫_ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (b x / physicalNorm g u x) * ⟪A z x, A u x⟫_ℝ) := by
    filter_upwards [hr, covectorCoordinates_physicalNorm g c hc u] with x hx hn
    change ‖A u x‖ = physicalNorm g u x at hn
    rw [hx, real_inner_smul_right]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_norm, hn]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (A z) (A w)).congr hp, ?_⟩
  rw [← covectorCoordinates_inner g c hc z w, L2.inner_def]
  exact integral_congr_ae hp

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]

private theorem flat_coordinates_ae (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    covectorCoordinates g c hc (F (compactTangentTensorEquiv g X))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => fiberCoordinates g c hc x (g.inner x (X.val x))) := by
  rw [hF, covectorCoordinates_core]
  apply (coreCoordinates_memLp g c hc α).coeFn_toLp.trans
  filter_upwards with x
  rw [hα]
  rfl

/-- Original metric duality identifies completed radial Ricci pairings literally. -/
theorem exists_metric_duality_radial_ricci_pairing
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ K * g.inner x v v) :
    ∃ F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
        ∃ α : compactForms (I := I) (M := M) 1,
          asCovector α.val = metricFlat g X.val ∧
          F (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
            oneL2 (ScalarComparison.baseCore g) α) ∧
      ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
        (b : ScalarComparison.ScalarL2 g) (w : CovectorL2 g),
        (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧
          b x ≤ ScalarComparison.physicalNorm g (F (compactTangentTensorEquiv g X)) x) →
        ScalarComparison.Aligned g (ScalarComparison.physicalNorm g)
          (F (compactTangentTensorEquiv g X)) w b →
        Integrable (fun x => (b x / Real.sqrt (g.inner x (X.val x) (X.val x))) *
          ricciTensor g x (X.val x) (X.val x)) (riemannianVolumeMeasure I M g) ∧
        vectorL2RicciForm g hR (compactTangentTensorEquiv g X : TensorL2 1 0 g) (F.symm w) =
          ∫ x, (b x / Real.sqrt (g.inner x (X.val x) (X.val x))) *
            ricciTensor g x (X.val x) (X.val x) ∂riemannianVolumeMeasure I M g := by
  classical
  obtain ⟨F, _F₁, hcore, _hcomm, _hgrad⟩ := exists_vector_covector_metric_duality g
  have hF (X : Core (I := I) (M := M)) :
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α := by
    obtain ⟨α, hα, h₀, _h₁⟩ := hcore X
    exact ⟨α, hα, h₀⟩
  refine ⟨F, hF, ?_⟩
  intro X b w hb hw
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hw0 : w = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g w]
        have hz : physicalNorm g w = 0 := Lp.ext (Eventually.of_forall fun x => isEmptyElim x)
        rw [hz, norm_zero]
      constructor
      · exact (integrable_zero M ℝ (riemannianVolumeMeasure I M g)).congr
          (Eventually.of_forall fun x => isEmptyElim x)
      · rw [hw0, map_zero, map_zero]
        exact (integral_eq_zero_of_ae (Eventually.of_forall fun x => isEmptyElim x)).symm
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      obtain ⟨α, hα, hαF⟩ := hF X
      obtain ⟨β, hβ, hβF⟩ := hF (ricciCoreField g X)
      let u : CovectorL2 g := F (compactTangentTensorEquiv g X)
      let z : CovectorL2 g := F (compactTangentTensorEquiv g (ricciCoreField g X))
      let A := covectorCoordinates g c hc
      have hp := aligned_inner_integral g c hc u w z b hb hw
      dsimp only at hp
      have hn := flat_norm_ae g F X α hα hαF
      have hz := flat_coordinates_ae g c hc F (ricciCoreField g X) β hβ hβF
      have hu := flat_coordinates_ae g c hc F X α hα hαF
      have hi : (fun x => (b x / physicalNorm g u x) * ⟪A z x, A u x⟫_ℝ)
          =ᵐ[riemannianVolumeMeasure I M g]
          (fun x => (b x / Real.sqrt (g.inner x (X.val x) (X.val x))) *
            ricciTensor g x (X.val x) (X.val x)) := by
        filter_upwards [hn, hz, hu] with x hnx hzx hux
        change physicalNorm g u x = _ at hnx
        change A z x = _ at hzx
        change A u x = _ at hux
        rw [hnx, hzx, hux, fiberCoordinates_inner]
        change _ * (g.inner x (ricciSharp g x (X.val x))
          (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
        rw [sharp_flat, inner_ricciSharp]
      refine ⟨hp.1.congr hi, ?_⟩
      rw [ricci_core_riesz]
      have hinner := F.inner_map_map
        (compactTangentTensorEquiv g (ricciCoreField g X) : TensorL2 1 0 g) (F.symm w)
      rw [F.apply_symm_apply] at hinner
      exact hinner.symm.trans (hp.2.trans (integral_congr_ae hi))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
