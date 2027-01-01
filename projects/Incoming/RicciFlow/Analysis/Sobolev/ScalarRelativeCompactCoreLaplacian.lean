/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeSubMarkov
import RicciFlow.Analysis.Sobolev.ScalarRelativeCountableCore

/-!
# Physical compact-core Laplacian and the relative generators

Green testing extends from actual compact smooth scalars to every ambient native
H¹ test. The relative resolvents and bounded generators therefore recover the
physical Laplacian, with its negative-generator sign, on supported compact data.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compact_green (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (v : M → ℝ))
    (hδ2 : MemLp (ΔG g v) 2 (riemannianVolumeMeasure I M g))
    (b : TensorH1Compl g 0 0) :
    scalarMinimalEnergy g
        (smoothToTensorH1Compl g 0 0
          (⟨SmoothCcTensor.ofScalar g v v.contMDiff hc⟩ : SmoothCcTensorH1 g 0 0)) b =
      -⟪hδ2.toLp (ΔG g v), scalarH1ToL2 g b⟫_ℝ := by
  refine UniformSpace.Completion.induction_on b
    (isClosed_eq (scalarMinimalEnergy g _).continuous
      (continuous_const.inner (scalarH1ToL2 g).continuous |>.neg)) ?_
  intro S
  change scalarMinimalEnergy g _ (smoothToTensorH1Compl g 0 0 S) =
    -⟪hδ2.toLp (ΔG g v), scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S)⟫_ℝ
  rw [scalarMinimalEnergy_symm, scalarMinimalEnergy_smoothToTensorH1Compl,
    SmoothCcTensor.scalar0_ofScalar]
  have hg := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
    (TensorRSField.scalar0_smooth S.toCcTensor.toSection) v.contMDiff hc
  change (∫ x, g.inner x
    (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
    (gradFun g v x) ∂riemannianVolumeMeasure I M g) =
    -(∫ x, TensorRSField.scalar0 S.toCcTensor.toSection x * ΔG g v x
      ∂riemannianVolumeMeasure I M g) at hg
  change (∫ x, g.inner x
    (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
    (gradFun g v x) ∂riemannianVolumeMeasure I M g) = _
  rw [hg, scalarH1ToL2_smoothToTensorH1Compl, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2),
    MemLp.coeFn_toLp hδ2] with x hx hy
  rw [hx, hy, Real.inner_apply]
  exact mul_comm _ _

/-- The physical Laplacian of a compact smooth scalar is in actual scalar L²,
and Green's identity holds against every ambient completed H¹ test. -/
theorem scalarMinimalEnergy_compact_laplacian (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (v : M → ℝ)) :
    ∃ hδ2 : MemLp (ΔG g v) 2 (riemannianVolumeMeasure I M g),
      ∀ b : TensorH1Compl g 0 0,
        scalarMinimalEnergy g
            (smoothToTensorH1Compl g 0 0
              (⟨SmoothCcTensor.ofScalar g v v.contMDiff hc⟩ : SmoothCcTensorH1 g 0 0)) b =
          -⟪hδ2.toLp (ΔG g v), scalarH1ToL2 g b⟫_ℝ := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs := Δ_g_contMDiff g v
  have hcδ := hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g v hc)
  exact ⟨hs.continuous.memLp_of_hasCompactSupport hcδ, compact_green g v hc _⟩

private lemma compact_lift_scalar (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : M → ℝ) (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hc : HasCompactSupport v) (hD : tsupport v ⊆ D)
    (h2 : MemLp v 2 (riemannianVolumeMeasure I M g)) :
    scalarH1ToL2 g (scalarRelativeCompactLift g D v hs hc hD) = h2.toLp v := by
  change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 _) = _
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x => congrFun (SmoothCcTensor.scalar0_ofScalar g v hs hc) x

omit [T2Space M] [SigmaCompactSpace M] in
private lemma laplacian_support (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I, M; ℝ⟯) : tsupport (ΔG g v) ⊆ tsupport (v : M → ℝ) := by
  apply (tsupport_divergence_g_subset g (gradG g v)).trans
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply support_gradFun_subset g v
  change gradFun g v x ≠ 0 at hx
  exact hx

private lemma compact_gradient_integrable (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (v : M → ℝ)) :
    Integrable (fun x => g.inner x (gradFun g v x) (gradFun g v x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g v x) (gradFun g v x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g v) (gradG g v)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hnot
  have hz : gradFun g v x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g v hne)
  exact hx (by simp only [hz, map_zero])

/-- Physical compact-core consistency for the existing relative resolvents and generators. -/
def ScalarRelativeCompactCoreLaplacianFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let j := (scalarH1ToL2 g).comp Q.subtypeL
  let F := scalarRelativeToL2 g D
  ∀ (v : C^∞⟮I, M; ℝ⟯)
    (hc : HasCompactSupport (v : M → ℝ)) (hD : tsupport (v : M → ℝ) ⊆ D),
    let δ : M → ℝ := ΔG g v
    let av : Q := scalarRelativeCompactLift g D v v.contMDiff hc hD
    ∃ (hδs : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ)
      (hδc : HasCompactSupport δ) (hδD : tsupport δ ⊆ D)
      (hv2 : MemLp (v : M → ℝ) 2 μ) (hδ2 : MemLp δ 2 μ),
      let aδ : Q := scalarRelativeCompactLift g D δ hδs hδc hδD
      let fv : Lp ℝ 2 μ := hv2.toLp v
      let fδ : Lp ℝ 2 μ := hδ2.toLp δ
      let kv : K := F av
      let kδ : K := F aδ
      tsupport δ ⊆ tsupport (v : M → ℝ) ∧
      j av = fv ∧ j aδ = fδ ∧
      (kv : Lp ℝ 2 μ) = fv ∧ (kδ : Lp ℝ 2 μ) = fδ ∧
      (∀ᵐ x ∂μ, fv x = v x ∧ fδ x = δ x) ∧
      (∀ b : TensorH1Compl g 0 0,
        scalarMinimalEnergy g av b = -⟪fδ, scalarH1ToL2 g b⟫_ℝ) ∧
      Integrable (fun x => g.inner x (gradFun g v x) (gradFun g v x)) μ ∧
      Integrable (fun x => v x * δ x) μ ∧
      scalarMinimalEnergy g av av =
        ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ ∧
      (∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ) =
        -(∫ x, v x * δ x ∂μ) ∧
      (∀ (r : ℝ) (hr : 0 < r),
        scalarRelativeVariationalSolution g D r hr (r • fv - fδ) = av ∧
        (r • scalarRelativeImageResolvent g D r hr) kv =
          kv + scalarRelativeImageResolvent g D r hr kδ ∧
        scalarRelativeBoundedGenerator g D r hr av =
          -(r • scalarRelativeVariationalSolution g D r hr fδ) ∧
        (r • (ContinuousLinearMap.id ℝ K -
          r • scalarRelativeImageResolvent g D r hr)) kv =
            -(r • scalarRelativeImageResolvent g D r hr kδ)) ∧
      Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        scalarRelativeBoundedGenerator g D r r.property av)
        atTop (𝓝 (-aδ)) ∧
      Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        ((r : ℝ) • (ContinuousLinearMap.id ℝ K -
          (r : ℝ) • scalarRelativeImageResolvent g D r r.property)) kv)
        atTop (𝓝 (-kδ))


/-- The actual compact-core Laplacian agrees with all relative resolvents and
the whole-rate strong limit of their bounded generators. -/
theorem scalarRelativeCompactCoreLaplacian (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeCompactCoreLaplacianFullProp g D := by
  intro v hc hD
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let δ := ΔG g v
  have hδs : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ := Δ_g_contMDiff g v
  have hδc : HasCompactSupport δ :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g v hc)
  have hδsupp : tsupport δ ⊆ tsupport (v : M → ℝ) := laplacian_support g v
  have hδD : tsupport δ ⊆ D := hδsupp.trans hD
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hv2 : MemLp (v : M → ℝ) 2 μ := v.contMDiff.continuous.memLp_of_hasCompactSupport hc
  have hδ2 : MemLp δ 2 μ := hδs.continuous.memLp_of_hasCompactSupport hδc
  refine ⟨hδs, hδc, hδD, hv2, hδ2, ?_⟩
  let av : Q := scalarRelativeCompactLift g D v v.contMDiff hc hD
  let aδ : Q := scalarRelativeCompactLift g D δ hδs hδc hδD
  let fv : Lp ℝ 2 μ := hv2.toLp v
  let fδ : Lp ℝ 2 μ := hδ2.toLp δ
  let kv : K := F av
  let kδ : K := F aδ
  have hjv : scalarH1ToL2 g av = fv := compact_lift_scalar g D v v.contMDiff hc hD hv2
  have hjδ : scalarH1ToL2 g aδ = fδ := compact_lift_scalar g D δ hδs hδc hδD hδ2
  have hgreen (b : TensorH1Compl g 0 0) :
      scalarMinimalEnergy g av b = -⟪fδ, scalarH1ToL2 g b⟫_ℝ :=
    (scalarMinimalEnergy_compact_laplacian g v hc).choose_spec b
  have henergy : scalarMinimalEnergy g av av =
      ∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ := by
    change scalarMinimalEnergy g (smoothToTensorH1Compl g 0 0 _)
      (smoothToTensorH1Compl g 0 0 _) = _
    rw [scalarMinimalEnergy_smoothToTensorH1Compl, SmoothCcTensor.scalar0_ofScalar]
  have hselfgreen : (∫ x, g.inner x (gradFun g v x) (gradFun g v x) ∂μ) =
      -(∫ x, v x * δ x ∂μ) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g
      v.contMDiff v.contMDiff hc
    exact h
  have hAr (r : ℝ) (hr : 0 < r) :
      scalarRelativeVariationalSolution g D r hr (r • fv - fδ) = av := by
    apply ((scalarRelativeVariationalSolution_eq_iff g D r hr (r • fv - fδ) av).2 ?_).symm
    intro b
    rw [hgreen, hjv, inner_sub_left, real_inner_smul_left]
    ring
  have hres (r : ℝ) (hr : 0 < r) :
      r • scalarRelativeVariationalSolution g D r hr fv =
        av + scalarRelativeVariationalSolution g D r hr fδ := by
    have h := hAr r hr
    rw [map_sub, map_smul] at h
    exact sub_eq_iff_eq_add.mp h
  have hB (r : ℝ) (hr : 0 < r) :
      scalarRelativeBoundedGenerator g D r hr av =
        -(r • scalarRelativeVariationalSolution g D r hr fδ) := by
    change r • (av - scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g av)) = _
    rw [hjv, map_smul, hres]
    simp only [sub_add_cancel_left, smul_neg]
  have hR (r : ℝ) (hr : 0 < r) :
      (r • scalarRelativeImageResolvent g D r hr) kv =
        kv + scalarRelativeImageResolvent g D r hr kδ := by
    change r • F (scalarRelativeVariationalSolution g D r hr (kv : Lp ℝ 2 μ)) =
      kv + F (scalarRelativeVariationalSolution g D r hr (kδ : Lp ℝ 2 μ))
    rw [show (kv : Lp ℝ 2 μ) = fv from hjv,
      show (kδ : Lp ℝ 2 μ) = fδ from hjδ]
    simpa only [map_smul, map_add] using congrArg F (hres r hr)
  have hBK (r : ℝ) (hr : 0 < r) :
      (r • (ContinuousLinearMap.id ℝ K - r • scalarRelativeImageResolvent g D r hr)) kv =
        -(r • scalarRelativeImageResolvent g D r hr kδ) := by
    change r • (kv - r • scalarRelativeImageResolvent g D r hr kv) = _
    rw [show r • scalarRelativeImageResolvent g D r hr kv =
      kv + scalarRelativeImageResolvent g D r hr kδ from hR r hr]
    simp only [sub_add_cancel_left, smul_neg]
  refine ⟨hδsupp, hjv, hjδ, hjv, hjδ, ?_, hgreen,
    compact_gradient_integrable g v hc, ?_, henergy, hselfgreen,
    (fun r hr => ⟨hAr r hr, hR r hr, hB r hr, hBK r hr⟩), ?_, ?_⟩
  · filter_upwards [MemLp.coeFn_toLp hv2, MemLp.coeFn_toLp hδ2] with x hx hy
    exact ⟨hx, hy⟩
  · exact (v.contMDiff.continuous.mul hδs.continuous).integrable_of_hasCompactSupport
      hδc.mul_left
  · have h := (tendsto_scalarRelativeVariationalSolution_smul g D aδ).neg
    change Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeBoundedGenerator g D r r.property av) atTop (𝓝 (-aδ))
    have h' : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        -((r : ℝ) • scalarRelativeVariationalSolution g D r r.property fδ))
        atTop (𝓝 (-aδ)) := by simpa only [map_smul, hjδ] using h
    exact h'.congr' (Eventually.of_forall fun r => (hB r r.property).symm)
  · have h := (tendsto_smul_scalarRelativeImageResolvent g D kδ).neg
    change Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      ((r : ℝ) • (ContinuousLinearMap.id ℝ K -
        (r : ℝ) • scalarRelativeImageResolvent g D r r.property)) kv) atTop (𝓝 (-kδ))
    exact h.congr' (Eventually.of_forall fun r => (hBK r r.property).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
