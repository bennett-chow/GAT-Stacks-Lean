import IndexTheory.Geometry.EtaEven3
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
import DifferentialGeometry.Topology.Manifold.Sigma
import DifferentialGeometry.Topology.Manifold.OpenTarget
import IndexTheory.DeRham.DeRhamMayerVietoris
import IndexTheory.Integration.OpenScalarIntegral

/-!
# Naturality and additivity of the even eta invariant

An orientation-preserving isometric diffeomorphism of closed oriented Riemannian three-manifolds
preserves the pointwise and `L²` pairings of forms and intertwines the odd signature operators,
so `etaEven`, `reducedEtaEven` and `kernelDimEven` agree. For a finite disjoint union the union
of component eigenbases is an eigenbasis, so the kernel dimension is additive, and the eta
invariants are additive when the defining Mellin integral converges on each component.
-/
/-!
# Isometry invariance of the even eta invariant

An orientation-preserving isometry `F : M ≃ N` of closed oriented Riemannian three-manifolds
pulls back an `L²` eigenbasis of the odd signature operator of `N` to one of `M` with the same
eigenvalues: pullback preserves the `L²` pairing of forms (pointwise by orthonormal frames,
globally by the change of variables for the Riemannian volume) and intertwines `B`. Hence
`etaEven`, `reducedEtaEven` and `kernelDimEven` agree.
-/

noncomputable section

open Set Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory

/-! ### Transporting a Hilbert basis along an isometric dense realization -/

/-- **Transfer of a realized Hilbert basis.** Let `J₁ : V → H₁` and `J₂ : W → H₂` be linear maps
into Hilbert spaces with `J₁` of dense range, and `P : W → V` surjective with
`⟪J₁ (P u), J₁ (P v)⟫ = ⟪J₂ u, J₂ v⟫`. A Hilbert basis `b i = J₂ (φ i)` of `H₂` transfers to a
Hilbert basis `b' i = J₁ (P (φ i))` of `H₁`. -/
theorem exists_hilbertBasis_of_isometric_transfer {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (J₁ : V →ₗ[ℝ] H₁) (J₂ : W →ₗ[ℝ] H₂) (P : W →ₗ[ℝ] V) (hP : Function.Surjective P)
    (hiso : ∀ u v, ⟪J₁ (P u), J₁ (P v)⟫ = ⟪J₂ u, J₂ v⟫)
    (hd₁ : Dense (Set.range J₁))
    {ι : Type*} (b : HilbertBasis ι ℝ H₂) (φ : ι → W) (hφ : ∀ i, J₂ (φ i) = b i) :
    ∃ b' : HilbertBasis ι ℝ H₁, ∀ i, b' i = J₁ (P (φ i)) := by
  classical
  set v : ι → H₁ := fun i => J₁ (P (φ i)) with hvdef
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪J₁ (P (φ i)), J₁ (P (φ j))⟫ = _
    rw [hiso, hφ, hφ]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  let U : H₂ →ₗᵢ[ℝ] H₁ := hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hUb : ∀ i, U (b i) = v i := by
    intro i
    change hv.orthogonalFamily.linearIsometry (b.repr (b i)) = v i
    rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul]
  have hU : ∀ w, J₁ (P w) = U (J₂ w) := by
    intro w
    set D := J₁ (P w) - U (J₂ w) with hD
    have hDv : ∀ i, ⟪D, v i⟫ = 0 := by
      intro i
      have h1 : ⟪J₁ (P w), v i⟫ = ⟪J₂ w, b i⟫ := by rw [← hφ i]; exact hiso w (φ i)
      have h2 : ⟪U (J₂ w), v i⟫ = ⟪J₂ w, b i⟫ := by rw [← hUb i]; exact U.inner_map_map _ _
      rw [hD, inner_sub_left, h1, h2, sub_self]
    have hDU : ∀ y, ⟪D, U y⟫ = 0 := by
      intro y
      let f : H₂ →L[ℝ] ℝ := (innerSL ℝ D).comp U.toContinuousLinearMap
      have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker f.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change ⟪D, U (b i)⟫ = 0
        rw [hUb]
        exact hDv i
      have hker := Submodule.topologicalClosure_minimal _ hle (by exact f.isClosed_ker)
      rw [b.dense_span] at hker
      exact hker Submodule.mem_top
    have hnorm : ⟪J₁ (P w), J₁ (P w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
      rw [hiso, U.inner_map_map]
    have e1 : ⟪D, U (J₂ w)⟫ = 0 := hDU _
    have hDD : ⟪D, D⟫ = 0 := by
      have e2 : ⟪J₁ (P w), U (J₂ w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
        rw [hD, inner_sub_left] at e1
        linarith
      have e3 : ⟪U (J₂ w), J₁ (P w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
        rw [real_inner_comm]
        exact e2
      rw [hD, inner_sub_left, inner_sub_right, inner_sub_right]
      linarith [hnorm, e3]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)
  set S := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hS : ∀ y, U y ∈ S := by
    have hle : Submodule.span ℝ (Set.range b) ≤ S.comap U.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change U (b i) ∈ S
      rw [hUb]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    have hcl : IsClosed ((S.comap U.toLinearMap : Submodule ℝ H₂) : Set H₂) :=
      (Submodule.span ℝ (Set.range v)).isClosed_topologicalClosure.preimage U.continuous
    have hmin := Submodule.topologicalClosure_minimal _ hle hcl
    rw [b.dense_span] at hmin
    intro y
    exact hmin Submodule.mem_top
  have hsub : Set.range J₁ ⊆ (S : Set H₁) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := hP u
    rw [hU]
    exact hS _
  refine ⟨HilbertBasis.mk hv (fun x _ => ?_), fun i => by rw [HilbertBasis.coe_mk]⟩
  exact (closure_minimal hsub (Submodule.span ℝ (Set.range v)).isClosed_topologicalClosure)
    (hd₁ x)

/-! ### Pullback preserves the pointwise and `L²` pairing of forms -/

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- **Pointwise naturality of the exterior pairing** under a linear isometry of tangent spaces. -/
theorem metricExteriorInnerAt_comp_isometry {n k : ℕ}
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (oM : ManifoldOrientation I M (n + 1)) (x : M) (y : N)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (hL : ∀ v w, gN.inner y (L v) (L w) = gM.inner x v w)
    (α β : TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt gM x (α.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
        (β.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _)) =
      metricExteriorInnerAt gN y α β := by
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis gM oM x (Nat.succ_pos n)
  let c := b.map L.toLinearEquiv
  have hc : ∀ i j, gN.inner y (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    change gN.inner y (L (b i)) (L (b j)) = _
    rw [hL]
    exact hb i j
  have h1 := factorial_mul_metricExteriorInnerAt gM x b hb
    (α.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
    (β.compContinuousLinearMap (L : TangentSpace I x →L[ℝ] _))
  have h2 := factorial_mul_metricExteriorInnerAt gN y c hc α β
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  apply mul_left_cancel₀ hk
  rw [h1, h2]
  rfl

variable [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- An isometric diffeomorphism pushes the Riemannian volume forward to the Riemannian
volume. -/
theorem map_riemannianVolumeMeasure_of_isometry
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N)
    (hiso : ∀ x v w, gN.inner (F x) (mfderiv I I F x v) (mfderiv I I F x w) = gM.inner x v w) :
    Measure.map F (riemannianVolumeMeasure (I := I) (M := M) gM) =
      riemannianVolumeMeasure (I := I) (M := N) gN := by
  have hpull : localPullMetric gN F F.isLocalDiffeomorph = gM := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    exact hiso x v w
  have hcard : ∀ y : N, {x : M | F x = y}.encard = ((1 : ℕ) : ℕ∞) := by
    intro y
    have hs : {x : M | F x = y} = {F.symm y} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro rfl; exact (F.symm_apply_apply x).symm
      · rintro rfl; exact F.apply_symm_apply y
    rw [hs, encard_singleton]
    rfl
  rw [riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric gM gN F.isLocalDiffeomorph
    hpull 1 hcard]
  simp

/-- **Pullback by an isometric diffeomorphism preserves the `L²` pairing of forms.** -/
theorem metricFormL2Inner_pullback_of_isometry {n k : ℕ}
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (oM : ManifoldOrientation I M (n + 1)) (F : M ≃ₘ⟮I, I⟯ N)
    (hiso : ∀ x v w, gN.inner (F x) (mfderiv I I F x v) (mfderiv I I F x w) = gM.inner x v w)
    (α β : DifferentialForm I N k) :
    metricFormL2Inner gM (DifferentialForm.pullback F F.contMDiff α) (DifferentialForm.pullback F F.contMDiff β) =
      metricFormL2Inner gN α β := by
  have hpt : ∀ x, metricExteriorInnerAt gM x ((DifferentialForm.pullback F F.contMDiff α) x)
      ((DifferentialForm.pullback F F.contMDiff β) x) = metricExteriorInnerAt gN (F x) (α (F x)) (β (F x)) := by
    intro x
    rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply]
    exact metricExteriorInnerAt_comp_isometry gM gN oM x (F x)
      (F.mfderivToContinuousLinearEquiv (by simp) x) (fun v w => hiso x v w) (α (F x)) (β (F x))
  unfold metricFormL2Inner
  simp_rw [hpt]
  have hmeas : Measurable (fun y => metricExteriorInnerAt gN y (α y) (β y)) :=
    (contMDiff_metricExteriorInnerAt gN α β).continuous.measurable
  rw [← map_riemannianVolumeMeasure_of_isometry gM gN F hiso,
    integral_map F.continuous.measurable.aemeasurable hmeas.aestronglyMeasurable]

end Pairing

/-! ### Isometry invariance of the even eta invariant -/

section EtaIsometry

open IndexTheory.SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [I.Boundaryless] in
private theorem pullback_eq_of_eq {k : ℕ} {f f' : M → N} (h : f = f')
    (hf : ContMDiff I I ∞ f) (hf' : ContMDiff I I ∞ f') (u : DifferentialForm I N k) :
    DifferentialForm.pullback f hf u = DifferentialForm.pullback f' hf' u := by
  subst h
  rfl

/-- The pullback of even forms by a diffeomorphism. -/
private def evenPullback (F : M ≃ₘ⟮I, I⟯ N) :
    (DifferentialForm I N 0 × DifferentialForm I N 2) →ₗ[ℝ]
      (DifferentialForm I M 0 × DifferentialForm I M 2) :=
  LinearMap.prodMap (DifferentialForm.pullbackLinearMap F F.contMDiff 0)
    (DifferentialForm.pullbackLinearMap F F.contMDiff 2)

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [I.Boundaryless] in
private theorem evenPullback_surjective (F : M ≃ₘ⟮I, I⟯ N) :
    Function.Surjective (evenPullback F) := by
  intro u
  refine ⟨(DifferentialForm.pullback F.symm F.symm.contMDiff u.1, DifferentialForm.pullback F.symm F.symm.contMDiff u.2), ?_⟩
  have hid : (F.symm : N → M) ∘ F = id := funext F.symm_apply_apply
  change (DifferentialForm.pullback F F.contMDiff (DifferentialForm.pullback F.symm F.symm.contMDiff u.1),
    DifferentialForm.pullback F F.contMDiff (DifferentialForm.pullback F.symm F.symm.contMDiff u.2)) = u
  rw [← DifferentialForm.pullback_comp, ← DifferentialForm.pullback_comp,
    pullback_eq_of_eq hid _ contMDiff_id, pullback_eq_of_eq hid _ contMDiff_id,
    DifferentialForm.pullback_id, DifferentialForm.pullback_id]

/-- Dense range of the `L²` realization of smooth even forms. -/
private theorem dense_range_evenFormToL2 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) : Dense (Set.range (evenFormToL2 g)) := by
  have hc := isEvenSignatureEigenbasis_canonical g o
  have hle : Submodule.span ℝ (Set.range (evenSigBasis g o)) ≤ LinearMap.range (evenFormToL2 g) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨evenSigForm g o i, hc.1 i⟩
  have hcl := Submodule.topologicalClosure_mono hle
  rw [(evenSigBasis g o).dense_span] at hcl
  intro x
  have hx : x ∈ (LinearMap.range (evenFormToL2 g)).topologicalClosure := hcl Submodule.mem_top
  have hx' : x ∈ ((LinearMap.range (evenFormToL2 g)).topologicalClosure : Set (evenFormL2 g)) := hx
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hx'
  exact hx'

/-- **Isometry invariance of the even eta invariant.** An orientation-preserving isometry
`F : (M, g_M, o_M) ≃ (N, g_N, o_N)` of closed oriented Riemannian three-manifolds preserves
`etaEven`, `reducedEtaEven` and `kernelDimEven`. -/
theorem etaEven_eq_of_isometry (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (oM : ManifoldOrientation I M 3) (oN : ManifoldOrientation I N 3) (F : M ≃ₘ⟮I, I⟯ N)
    (hiso : ∀ x v w, gN.inner (F x) (mfderiv I I F x v) (mfderiv I I F x w) = gM.inner x v w)
    (hor : F.preservesOrientation oM oN) :
    etaEven gM oM = etaEven gN oN ∧ reducedEtaEven gM oM = reducedEtaEven gN oN ∧
      kernelDimEven gM oM = kernelDimEven gN oN := by
  have hN := isEvenSignatureEigenbasis_canonical gN oN
  have hinner : ∀ u v, ⟪evenFormToL2 gM (evenPullback F u), evenFormToL2 gM (evenPullback F v)⟫ =
      ⟪evenFormToL2 gN u, evenFormToL2 gN v⟫ := by
    intro u v
    rw [inner_evenFormToL2, inner_evenFormToL2]
    change metricFormL2Inner gM (DifferentialForm.pullback F F.contMDiff u.1) (DifferentialForm.pullback F F.contMDiff v.1) +
        metricFormL2Inner gM (DifferentialForm.pullback F F.contMDiff u.2) (DifferentialForm.pullback F F.contMDiff v.2) = _
    rw [metricFormL2Inner_pullback_of_isometry gM gN oM F hiso,
      metricFormL2Inner_pullback_of_isometry gM gN oM F hiso]
  obtain ⟨b', hb'⟩ := exists_hilbertBasis_of_isometric_transfer (evenFormToL2 gM)
    (evenFormToL2 gN) (evenPullback F) (evenPullback_surjective F) hinner
    (dense_range_evenFormToL2 gM oM) (evenSigBasis gN oN) (evenSigForm gN oN) hN.1
  have hM : IsEvenSignatureEigenbasis gM oM b' (fun i => evenPullback F (evenSigForm gN oN i))
      (evenSigEigenvalue gN oN) := by
    refine ⟨fun i => (hb' i).symm, fun i => ?_⟩
    have h := evenSignatureOperator3_pullback gM gN oM oN F.contMDiff F.isLocalDiffeomorph hiso
      (fun x => hor x) (evenSigForm gN oN i)
    change evenSignatureOperator3 gM oM (DifferentialForm.pullback F F.contMDiff (evenSigForm gN oN i).1,
      DifferentialForm.pullback F F.contMDiff (evenSigForm gN oN i).2) = _
    rw [h, hN.2 i]
    change (DifferentialForm.pullback F F.contMDiff (evenSigEigenvalue gN oN i • (evenSigForm gN oN i).1),
      DifferentialForm.pullback F F.contMDiff (evenSigEigenvalue gN oN i • (evenSigForm gN oN i).2)) = _
    rw [DifferentialForm.pullback_smul, DifferentialForm.pullback_smul]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [etaEven_eq gM oM hM, etaEven_eq gN oN hN]
  · rw [reducedEtaEven_eq gM oM hM, reducedEtaEven_eq gN oN hN]
  · rw [kernelDimEven_eq gM oM hM, kernelDimEven_eq gN oN hN]

end EtaIsometry


/-! ### Finite disjoint unions -/

section SigmaForms

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace DifferentialGeometry.normedSpaceTangentSpace

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H}
  {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)]

omit [∀ i, IsManifold I ∞ (X i)] in
/-- The component inclusions of a disjoint union have identity derivative. -/
theorem mfderiv_sigmaMk_eq_id (i : ι) (x : X i) :
    mfderiv I I (Sigma.mk i : X i → Σ j, X j) x = ContinuousLinearMap.id ℝ E := by
  have hchart : writtenInExtChartAt I I x (Sigma.mk i : X i → Σ j, X j) =ᶠ[𝓝[range I]
      (extChartAt I x x)] id := by
    have hmem : I.symm ⁻¹' (chartAt H x).target ∩ range I ∈
        𝓝[range I] (extChartAt I x x) := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT, ⟨z, rfl⟩⟩
    simp [writtenInExtChartAt, extChartAt, Topology.sigmaChartedSpace_chartAt,
      sigma_mk_injective.extend_apply (chartAt H x),
      (chartAt H x).right_inv (by simpa [Set.mem_preimage, I.left_inv] using hyT)]
  have hd : HasMFDerivAt I I (Sigma.mk i : X i → Σ j, X j) x
      (ContinuousLinearMap.id ℝ E) := by
    refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
    exact (hasFDerivWithinAt_id _ (range I)).congr_of_eventuallyEq hchart
      (by simp [writtenInExtChartAt, extChartAt, Topology.sigmaChartedSpace_chartAt,
        sigma_mk_injective.extend_apply (chartAt H x)])
  exact hd.mfderiv

/-- The component inclusion as a diffeomorphism onto its (open) range. -/
private def sigmaRangeDiffeo (j : ι) :
    X j ≃ₘ⟮I, I⟯ (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).image :=
  Topology.diffeomorphRangeOfInjective _ sigma_mk_injective

private theorem sigmaRangeDiffeo_apply (j : ι) (y : X j) :
    ((sigmaRangeDiffeo (I := I) j y : _) : Σ j, X j) = ⟨j, y⟩ :=
  Topology.diffeomorphRangeOfInjective_apply _ _ y

private theorem mfderiv_sigmaRangeDiffeo (j : ι) (y : X j) :
    mfderiv I I (sigmaRangeDiffeo (I := I) (X := X) j) y = ContinuousLinearMap.id ℝ E := by
  rw [← Topology.mfderiv_subtypeVal_comp]
  exact mfderiv_sigmaMk_eq_id j y

private theorem mfderiv_sigmaRangeDiffeo_symm (j : ι) (y : X j) :
    mfderiv I I (sigmaRangeDiffeo (I := I) (X := X) j).symm (sigmaRangeDiffeo (I := I) j y) =
      ContinuousLinearMap.id ℝ E := by
  have hc := mfderiv_comp y
    ((sigmaRangeDiffeo (I := I) (X := X) j).symm.contMDiff.mdifferentiableAt (by simp))
    ((sigmaRangeDiffeo (I := I) (X := X) j).contMDiff.mdifferentiableAt (by simp))
  have hid : ((sigmaRangeDiffeo (I := I) (X := X) j).symm : _ → X j) ∘
      sigmaRangeDiffeo (I := I) (X := X) j = id :=
    funext (sigmaRangeDiffeo (I := I) (X := X) j).symm_apply_apply
  rw [hid, mfderiv_id, mfderiv_sigmaRangeDiffeo] at hc
  ext v
  exact (congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L v) hc).symm

private theorem sigmaGlue_smooth {k : ℕ} (α : ∀ j, DifferentialForm I (X j) k)
    (p : Σ j, X j) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (DeRham.formCoord I p (fun q => (α q.1 q.2 : E [⋀^Fin k]→L[ℝ] ℝ))) p := by
  obtain ⟨j, x⟩ := p
  have hval : ∀ q : (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).image,
      (α q.val.1 q.val.2 : E [⋀^Fin k]→L[ℝ] ℝ) =
        DifferentialForm.pullback (sigmaRangeDiffeo (I := I) (X := X) j).symm
          (sigmaRangeDiffeo (I := I) (X := X) j).symm.contMDiff (α j) q := by
    intro q
    obtain ⟨y, rfl⟩ : ∃ y, sigmaRangeDiffeo (I := I) (X := X) j y = q :=
      ⟨(sigmaRangeDiffeo (I := I) (X := X) j).symm q,
        (sigmaRangeDiffeo (I := I) (X := X) j).apply_symm_apply q⟩
    have e1 : (α (sigmaRangeDiffeo (I := I) (X := X) j y : Σ j, X j).1
        (sigmaRangeDiffeo (I := I) (X := X) j y : Σ j, X j).2 : E [⋀^Fin k]→L[ℝ] ℝ) =
        α j y := by
      rw [sigmaRangeDiffeo_apply]
    rw [e1, DifferentialForm.pullback_apply, mfderiv_sigmaRangeDiffeo_symm,
      (sigmaRangeDiffeo (I := I) (X := X) j).symm_apply_apply]
    ext v
    rfl
  have hmem : (⟨j, x⟩ : Σ j, X j) ∈
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).image := ⟨x, rfl⟩
  refine (DeRham.contMDiffAt_opens_section_iff I
    (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).image _
      ⟨⟨j, x⟩, hmem⟩).mp ?_
  have h := (DifferentialForm.pullback (sigmaRangeDiffeo (I := I) (X := X) j).symm
    (sigmaRangeDiffeo (I := I) (X := X) j).symm.contMDiff (α j)).contMDiff_toFun ⟨⟨j, x⟩, hmem⟩
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) q) (hval q)

/-- **Gluing forms on a disjoint union** from forms on its components. -/
def sigmaGlueForm {k : ℕ} (α : ∀ j, DifferentialForm I (X j) k) :
    DifferentialForm I (Σ j, X j) k :=
  DeRham.formOfCoord I (fun q => (α q.1 q.2 : E [⋀^Fin k]→L[ℝ] ℝ)) (sigmaGlue_smooth α)

omit [Nonempty H] in
/-- A form on a disjoint union is determined by its pullbacks to the components. -/
theorem sigma_form_ext {k : ℕ} [Nonempty H] {u v : DifferentialForm I (Σ j, X j) k}
    (h : ∀ j, DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff u =
      DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff v) :
    u = v := by
  apply ContMDiffSection.ext
  rintro ⟨j, x⟩
  have h1 := congrArg (fun w : DifferentialForm I (X j) k => w x) (h j)
  simp only [DifferentialForm.pullback_apply, mfderiv_sigmaMk_eq_id] at h1
  ext w
  exact congrArg (fun A => A w) h1

/-- The glued form pulls back to the given form on each component. -/
theorem sigmaGlueForm_pullback {k : ℕ} (α : ∀ j, DifferentialForm I (X j) k) (j : ι) :
    DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
      (sigmaGlueForm α) = α j := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.pullback_apply]
  change (α j x).compContinuousLinearMap (mfderiv I I (Sigma.mk j : X j → Σ j, X j) x) = α j x
  rw [mfderiv_sigmaMk_eq_id]
  ext v
  rfl

end SigmaForms


/-! ### Spectral additivity over a finite disjoint union of spectra -/

section SpectralSigma

open IndexTheory.SpectralEta

private theorem mellin_congr_Ioi' {f g : ℝ → ℂ} (h : EqOn f g (Ioi 0)) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [h ht])

/-- **Additivity of the (unreduced) eta invariant over a finite disjoint union of spectra.**
The heat traces must be summable for `t > 0` and their Mellin integrals at `1/2` must converge
(this convergence is the analytic input: `spectralEtaZero` is the Bochner integral, which is
additive only on integrable functions). -/
theorem spectralEtaZero_sigma {ι : Type*} [Fintype ι] {κ : ι → Type*} (lam : ∀ i, κ i → ℝ)
    (hsum : ∀ i (t : ℝ), 0 < t →
      Summable fun a => ‖(lam i a : ℂ) * ((Real.exp (-(lam i a ^ 2) * t) : ℝ) : ℂ)‖)
    (hm : ∀ i, MellinConvergent (signedHeatTrace (lam i)) ((0 + 1) / 2)) :
    spectralEtaZero (fun p : Σ i, κ i => lam p.1 p.2) = ∑ i, spectralEtaZero (lam i) := by
  have hEq : EqOn (signedHeatTrace (fun p : Σ i, κ i => lam p.1 p.2))
      (fun t => ∑ i, signedHeatTrace (lam i) t) (Ioi 0) := by
    intro t ht
    have hs : Summable fun p : Σ i, κ i =>
        ((lam p.1 p.2 : ℝ) : ℂ) * ((Real.exp (-(lam p.1 p.2 ^ 2) * t) : ℝ) : ℂ) := by
      refine Summable.of_norm ?_
      exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun i => hsum i t ht, Summable.of_finite⟩
    unfold signedHeatTrace
    rw [hs.tsum_sigma, tsum_fintype]
  unfold spectralEtaZero spectralEtaMellin
  rw [mellin_congr_Ioi' hEq, ← Finset.sum_div]
  congr 1
  unfold mellin
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => hm i)

/-- **Additivity of the kernel dimension.** -/
theorem spectralKernelDim_sigma {ι : Type*} [Fintype ι] {κ : ι → Type*} (lam : ∀ i, κ i → ℝ)
    (hfin : ∀ i, Finite {a // lam i a = 0}) :
    spectralKernelDim (fun p : Σ i, κ i => lam p.1 p.2) = ∑ i, spectralKernelDim (lam i) := by
  let e : {p : Σ i, κ i // lam p.1 p.2 = 0} ≃ Σ i, {a // lam i a = 0} :=
    ⟨fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [spectralKernelDim, Nat.card_congr e, Nat.card_sigma]
  rfl

end SpectralSigma

/-! ### A Hilbert basis of a space spanned by finitely many isometric pieces -/

private theorem exists_isometry_of_transfer {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (J₁ : V →ₗ[ℝ] H₁) (J₂ : W →ₗ[ℝ] H₂) (P : W →ₗ[ℝ] V)
    (hiso : ∀ u v, ⟪J₁ (P u), J₁ (P v)⟫ = ⟪J₂ u, J₂ v⟫)
    {κ : Type*} (b : HilbertBasis κ ℝ H₂) (φ : κ → W) (hφ : ∀ a, J₂ (φ a) = b a)
    (hv : Orthonormal ℝ fun a => J₁ (P (φ a))) :
    ∃ U : H₂ →ₗᵢ[ℝ] H₁, (∀ a, U (b a) = J₁ (P (φ a))) ∧ ∀ w, J₁ (P w) = U (J₂ w) := by
  classical
  set v : κ → H₁ := fun a => J₁ (P (φ a))
  let U : H₂ →ₗᵢ[ℝ] H₁ := hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hUb : ∀ a, U (b a) = v a := by
    intro a
    change hv.orthogonalFamily.linearIsometry (b.repr (b a)) = v a
    rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul]
  refine ⟨U, hUb, fun w => ?_⟩
  set D := J₁ (P w) - U (J₂ w) with hD
  have hDv : ∀ a, ⟪D, v a⟫ = 0 := by
    intro a
    have h1 : ⟪J₁ (P w), v a⟫ = ⟪J₂ w, b a⟫ := by rw [← hφ a]; exact hiso w (φ a)
    have h2 : ⟪U (J₂ w), v a⟫ = ⟪J₂ w, b a⟫ := by rw [← hUb a]; exact U.inner_map_map _ _
    rw [hD, inner_sub_left, h1, h2, sub_self]
  have hDU : ∀ y, ⟪D, U y⟫ = 0 := by
    intro y
    let f : H₂ →L[ℝ] ℝ := (innerSL ℝ D).comp U.toContinuousLinearMap
    have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker f.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change ⟪D, U (b a)⟫ = 0
      rw [hUb]
      exact hDv a
    have hker := Submodule.topologicalClosure_minimal _ hle (by exact f.isClosed_ker)
    rw [b.dense_span] at hker
    exact hker Submodule.mem_top
  have hnorm : ⟪J₁ (P w), J₁ (P w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
    rw [hiso, U.inner_map_map]
  have e1 : ⟪D, U (J₂ w)⟫ = 0 := hDU _
  have hDD : ⟪D, D⟫ = 0 := by
    have e2 : ⟪J₁ (P w), U (J₂ w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
      rw [hD, inner_sub_left] at e1
      linarith
    have e3 : ⟪U (J₂ w), J₁ (P w)⟫ = ⟪U (J₂ w), U (J₂ w)⟫ := by
      rw [real_inner_comm]
      exact e2
    rw [hD, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [hnorm, e3]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)

/-- **Hilbert basis from finitely many isometric pieces.** If `V` is spanned by the images of
finitely many maps `P i : W i → V` that are isometric for `J₂ i` and mutually orthogonal, and
`J₁` has dense range, the realized Hilbert bases `b i` of the pieces assemble to a Hilbert basis
of `H₁` indexed by the disjoint union. -/
theorem exists_hilbertBasis_sigma_transfer {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (J₁ : V →ₗ[ℝ] H₁) (hd₁ : Dense (Set.range J₁))
    {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {H₂ : ι → Type*} [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace ℝ (H₂ i)]
    (J₂ : ∀ i, W i →ₗ[ℝ] H₂ i) (P : ∀ i, W i →ₗ[ℝ] V)
    (hiso : ∀ i u v, ⟪J₁ (P i u), J₁ (P i v)⟫ = ⟪J₂ i u, J₂ i v⟫)
    (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J₁ (P i u), J₁ (P j v)⟫ = 0)
    (hspan : ∀ x : V, ∃ w : ∀ i, W i, x = ∑ i, P i (w i))
    {κ : ι → Type*} (b : ∀ i, HilbertBasis (κ i) ℝ (H₂ i)) (φ : ∀ i, κ i → W i)
    (hφ : ∀ i a, J₂ i (φ i a) = b i a) :
    ∃ b' : HilbertBasis (Σ i, κ i) ℝ H₁, ∀ p, b' p = J₁ (P p.1 (φ p.1 p.2)) := by
  classical
  set v : (Σ i, κ i) → H₁ := fun p => J₁ (P p.1 (φ p.1 p.2)) with hvdef
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, c⟩
    by_cases hij : i = j
    · subst hij
      change ⟪J₁ (P i (φ i a)), J₁ (P i (φ i c))⟫ = _
      rw [hiso, hφ, hφ, (orthonormal_iff_ite.mp (b i).orthonormal) a c]
      by_cases hac : a = c
      · subst hac; simp
      · rw [ite_eq_right hac, ite_eq_right]
        intro h
        exact hac (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · change ⟪J₁ (P i (φ i a)), J₁ (P j (φ j c))⟫ = _
      rw [horth i j hij, ite_eq_right]
      intro h
      exact hij (Sigma.mk.inj_iff.mp h).1
  have hvi : ∀ i, Orthonormal ℝ fun a => J₁ (P i (φ i a)) := fun i =>
    hv.comp (Sigma.mk i) sigma_mk_injective
  choose U hUb hU using fun i =>
    exists_isometry_of_transfer J₁ (J₂ i) (P i) (hiso i) (b i) (φ i) (hφ i) (hvi i)
  set S := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hS : ∀ i y, U i y ∈ S := by
    intro i
    have hle : Submodule.span ℝ (Set.range (b i)) ≤ S.comap (U i).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change U i (b i a) ∈ S
      rw [hUb]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨i, a⟩, rfl⟩)
    have hcl : IsClosed ((S.comap (U i).toLinearMap : Submodule ℝ (H₂ i)) : Set (H₂ i)) :=
      (Submodule.span ℝ (Set.range v)).isClosed_topologicalClosure.preimage (U i).continuous
    have hmin := Submodule.topologicalClosure_minimal _ hle hcl
    rw [(b i).dense_span] at hmin
    intro y
    exact hmin Submodule.mem_top
  have hsub : Set.range J₁ ⊆ (S : Set H₁) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := hspan x
    rw [map_sum]
    exact Submodule.sum_mem _ (fun i _ => by rw [hU]; exact hS i _)
  refine ⟨HilbertBasis.mk hv (fun x _ => ?_), fun p => by rw [HilbertBasis.coe_mk]⟩
  exact (closure_minimal hsub (Submodule.span ℝ (Set.range v)).isClosed_topologicalClosure)
    (hd₁ x)


/-! ### Extension by zero from a component -/

section SigmaExt

variable {ι : Type} [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H}
  {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)]

/-- Extension by zero of a form on one component. -/
def sigmaExtForm (i : ι) {k : ℕ} (α : DifferentialForm I (X i) k) :
    DifferentialForm I (Σ i, X i) k :=
  sigmaGlueForm (Pi.single (M := fun j => DifferentialForm I (X j) k) i α)

theorem sigmaExtForm_pullback (i j : ι) {k : ℕ} (α : DifferentialForm I (X i) k) :
    DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
      (sigmaExtForm i α) = Pi.single (M := fun j => DifferentialForm I (X j) k) i α j :=
  sigmaGlueForm_pullback _ j

private theorem sigmaExtForm_add (i : ι) {k : ℕ} (α β : DifferentialForm I (X i) k) :
    sigmaExtForm i (α + β) = sigmaExtForm i α + sigmaExtForm i β := by
  apply sigma_form_ext
  intro j
  rw [DifferentialForm.pullback_add, sigmaExtForm_pullback, sigmaExtForm_pullback,
    sigmaExtForm_pullback, Pi.single_add]
  rfl

private theorem sigmaExtForm_smul (i : ι) {k : ℕ} (c : ℝ) (α : DifferentialForm I (X i) k) :
    sigmaExtForm i (c • α) = c • sigmaExtForm i α := by
  apply sigma_form_ext
  intro j
  rw [DifferentialForm.pullback_smul, sigmaExtForm_pullback, sigmaExtForm_pullback,
    Pi.single_smul]
  rfl

/-- The extension by zero of even forms from one component, as a linear map. -/
private def sigmaExtEven (i : ι) :
    (DifferentialForm I (X i) 0 × DifferentialForm I (X i) 2) →ₗ[ℝ]
      (DifferentialForm I (Σ i, X i) 0 × DifferentialForm I (Σ i, X i) 2) where
  toFun u := (sigmaExtForm i u.1, sigmaExtForm i u.2)
  map_add' u v := by
    change (sigmaExtForm i (u.1 + v.1), sigmaExtForm i (u.2 + v.2)) = _
    rw [sigmaExtForm_add, sigmaExtForm_add]
    rfl
  map_smul' c u := by
    change (sigmaExtForm i (c • u.1), sigmaExtForm i (c • u.2)) = _
    rw [sigmaExtForm_smul, sigmaExtForm_smul]
    rfl

private theorem pullback_sum_sigmaExt [Fintype ι] {k : ℕ} (j : ι)
    (w : ∀ i, DifferentialForm I (X i) k) :
    DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
      (∑ i, sigmaExtForm i (w i)) = w j := by
  rw [show DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
      (∑ i, sigmaExtForm i (w i)) = ∑ i, DifferentialForm.pullback (Sigma.mk j)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
      (sigmaExtForm i (w i)) from map_sum (DifferentialForm.pullbackLinearMap (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff k)
        (fun i => sigmaExtForm i (w i)) Finset.univ]
  simp_rw [sigmaExtForm_pullback]
  exact Fintype.sum_pi_single j w

private theorem eq_sum_sigmaExt [Fintype ι] {k : ℕ} (u : DifferentialForm I (Σ i, X i) k) :
    u = ∑ i, sigmaExtForm i (DifferentialForm.pullback (Sigma.mk i)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff u) := by
  apply sigma_form_ext
  intro j
  rw [pullback_sum_sigmaExt]

omit [DecidableEq ι] in
private theorem sigmaMk_orientation [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (i : ι) (x : X i) :
    Orientation.map (Fin 3) ((Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i
      x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv ((o i).orientation x) =
      (Topology.manifoldOrientationUnion hdim o).orientation (⟨i, x⟩ : Σ j, X j) := by
  have he : ((Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i
      x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv = LinearEquiv.refl ℝ E := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun L : E →L[ℝ] E => L v) (mfderiv_sigmaMk_eq_id i x)
  rw [he]
  change (Orientation.map (Fin 3) (LinearEquiv.refl ℝ E)) ((o i).orientation x) =
    (o i).orientation x
  simp only [Orientation.map_refl]
  rfl

end SigmaExt

/-! ### The even eta invariant of a finite disjoint union -/

section SigmaEta

open IndexTheory.SpectralEta

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)]

private local instance instMeasSig : MeasurableSpace (Σ i, X i) := borel (Σ i, X i)
private local instance : BorelSpace (Σ i, X i) := ⟨rfl⟩
private local instance instMeasComp (i : ι) : MeasurableSpace (X i) := borel (X i)
private local instance (i : ι) : BorelSpace (X i) := ⟨rfl⟩
private local instance instMeasOpenSig (U : TopologicalSpace.Opens (Σ i, X i)) :
    MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens (Σ i, X i)) : BorelSpace U := ⟨rfl⟩

omit [DecidableEq ι] in
/-- **Integration over a disjoint union** with a metric restricting to `q i` on each component. -/
theorem integral_sigma_of_isometry (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (f : (Σ i, X i) → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂riemannianVolumeMeasure (I := I) (M := Σ i, X i) g =
      ∑ i, ∫ x, f ⟨i, x⟩ ∂riemannianVolumeMeasure (I := I) (M := X i) (q i) := by
  classical
  let s : ι → Set (Σ i, X i) := fun i => range (Sigma.mk i)
  have hcover : (⋃ i, s i) = univ := by
    apply eq_univ_of_forall
    rintro ⟨i, x⟩
    exact mem_iUnion.mpr ⟨i, x, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (congrArg Sigma.fst hy).symm
  have hint : Integrable f (riemannianVolumeMeasure (I := I) (M := Σ i, X i) g) := by
    let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) g
    simpa using hf.continuousOn.integrableOn_compact isCompact_univ
  rw [← setIntegral_univ, ← hcover, integral_iUnion_fintype
    (fun i => isClosed_range_sigmaMk.measurableSet) hdisj (fun i => hint.integrableOn)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let W := (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).image
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  have hr := setIntegral_restrictOpen g W f univ
  simp only [preimage_univ, univ_inter, Measure.restrict_univ] at hr
  change ∫ x in (W : Set (Σ i, X i)), f x ∂riemannianVolumeMeasure (I := I) (M := Σ i, X i) g = _
  rw [← hr]
  have hiso : ∀ x v w, (g.restrictOpen W).inner (sigmaRangeDiffeo (I := I) (X := X) i x)
      (mfderiv I I (sigmaRangeDiffeo (I := I) (X := X) i) x v)
      (mfderiv I I (sigmaRangeDiffeo (I := I) (X := X) i) x w) = (q i).inner x v w := by
    intro x v w
    rw [mfderiv_sigmaRangeDiffeo]
    have hp : ((sigmaRangeDiffeo (I := I) (X := X) i x : W) : Σ i, X i) = ⟨i, x⟩ :=
      sigmaRangeDiffeo_apply i x
    have key : ∀ p : Σ i, X i, p = ⟨i, x⟩ → g.inner p v w = (q i).inner x v w := by
      rintro p rfl
      exact hg i x v w
    exact key _ hp
  rw [← map_riemannianVolumeMeasure_of_isometry (q i) (g.restrictOpen W)
    (sigmaRangeDiffeo (I := I) (X := X) i) hiso,
    integral_map (f := fun y : W => f y.val)
      (sigmaRangeDiffeo (I := I) (X := X) i).continuous.measurable.aemeasurable
      (hf.comp continuous_subtype_val).measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change f ((sigmaRangeDiffeo (I := I) (X := X) i x : W) : Σ i, X i) = f ⟨i, x⟩
  rw [sigmaRangeDiffeo_apply]

omit [DecidableEq ι] in
/-- **The `L²` pairing on a disjoint union** is the sum of the component pairings of the
pullbacks. -/
theorem metricFormL2Inner_sigma (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) {k : ℕ} (u v : DifferentialForm I (Σ i, X i) k) :
    metricFormL2Inner g u v = ∑ i, metricFormL2Inner (q i)
      (DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff u)
      (DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff v) := by
  unfold metricFormL2Inner
  rw [integral_sigma_of_isometry g q hg _ (contMDiff_metricExteriorInnerAt g u v).continuous]
  refine Finset.sum_congr rfl (fun i _ => integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_))
  change metricExteriorInnerAt g ⟨i, x⟩ (u ⟨i, x⟩) (v ⟨i, x⟩) =
    metricExteriorInnerAt (q i) x ((u ⟨i, x⟩).compContinuousLinearMap
      (mfderiv I I (Sigma.mk i : X i → Σ i, X i) x))
      ((v ⟨i, x⟩).compContinuousLinearMap (mfderiv I I (Sigma.mk i : X i → Σ i, X i) x))
  rw [mfderiv_sigmaMk_eq_id]
  exact (metricExteriorInnerAt_comp_isometry (q i) g (o i) x ⟨i, x⟩
    (ContinuousLinearEquiv.refl ℝ E) (fun v w => hg i x v w) (u ⟨i, x⟩) (v ⟨i, x⟩)).symm

private theorem metricFormL2Inner_sigmaExt_same (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (i : ι) {k : ℕ} (α β : DifferentialForm I (X i) k) :
    metricFormL2Inner g (sigmaExtForm i α) (sigmaExtForm i β) = metricFormL2Inner (q i) α β := by
  rw [metricFormL2Inner_sigma g q hg o]
  simp_rw [sigmaExtForm_pullback]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, metricFormL2Inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem metricFormL2Inner_sigmaExt_ne (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) {i j : ι} (hij : i ≠ j) {k : ℕ}
    (α : DifferentialForm I (X i) k) (β : DifferentialForm I (X j) k) :
    metricFormL2Inner g (sigmaExtForm i α) (sigmaExtForm j β) = 0 := by
  rw [metricFormL2Inner_sigma g q hg o]
  simp_rw [sigmaExtForm_pullback]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  by_cases hli : l = i
  · subst hli
    rw [Pi.single_eq_of_ne (M := fun j => DifferentialForm I (X j) k) hij β,
      metricFormL2Inner_zero_right]
  · rw [Pi.single_eq_of_ne hli, metricFormL2Inner_zero_left]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [∀ i, T2Space (X i)]
  [∀ i, CompactSpace (X i)] in
private theorem pullback_evenSig_sigma [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (hdim : Module.finrank ℝ E = 3) (i : ι)
    (u : DifferentialForm I (Σ i, X i) 0 × DifferentialForm I (Σ i, X i) 2) :
    evenSignatureOperator3 (q i) (o i)
      (DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff u.1,
      DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff u.2) =
      (DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff
          (evenSignatureOperator3 g (Topology.manifoldOrientationUnion hdim o) u).1,
      DifferentialForm.pullback (Sigma.mk i)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff
          (evenSignatureOperator3 g (Topology.manifoldOrientationUnion hdim o) u).2) :=
  evenSignatureOperator3_pullback (q i) g (o i) (Topology.manifoldOrientationUnion hdim o)
    (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff
    (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i)
    (fun x v w => by rw [mfderiv_sigmaMk_eq_id]; exact hg i x v w)
    (fun x => sigmaMk_orientation hdim o i x) u

/-- **A realized eigenbasis of `B` on a finite disjoint union** from eigenbases of the
components (extended by zero), with the eigenvalues listed over the disjoint union. -/
theorem exists_isEvenSignatureEigenbasis_sigma (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (hdim : Module.finrank ℝ E = 3) :
    ∃ b : HilbertBasis (Σ i, evenSigIdx (q i) (o i)) ℝ (evenFormL2 g),
      IsEvenSignatureEigenbasis g (Topology.manifoldOrientationUnion hdim o) b
        (fun p => sigmaExtEven p.1 (evenSigForm (q p.1) (o p.1) p.2))
        (fun p => evenSigEigenvalue (q p.1) (o p.1) p.2) := by
  set oS := Topology.manifoldOrientationUnion hdim o
  have hiso : ∀ i u v, ⟪evenFormToL2 g (sigmaExtEven i u), evenFormToL2 g (sigmaExtEven i v)⟫ =
      ⟪evenFormToL2 (q i) u, evenFormToL2 (q i) v⟫ := by
    intro i u v
    rw [inner_evenFormToL2, inner_evenFormToL2]
    change metricFormL2Inner g (sigmaExtForm i u.1) (sigmaExtForm i v.1) +
      metricFormL2Inner g (sigmaExtForm i u.2) (sigmaExtForm i v.2) = _
    rw [metricFormL2Inner_sigmaExt_same g q hg o, metricFormL2Inner_sigmaExt_same g q hg o]
  have horth : ∀ i j, i ≠ j → ∀ u v,
      ⟪evenFormToL2 g (sigmaExtEven i u), evenFormToL2 g (sigmaExtEven j v)⟫ = 0 := by
    intro i j hij u v
    rw [inner_evenFormToL2]
    change metricFormL2Inner g (sigmaExtForm i u.1) (sigmaExtForm j v.1) +
      metricFormL2Inner g (sigmaExtForm i u.2) (sigmaExtForm j v.2) = 0
    rw [metricFormL2Inner_sigmaExt_ne g q hg o hij, metricFormL2Inner_sigmaExt_ne g q hg o hij,
      add_zero]
  have hspan : ∀ x : DifferentialForm I (Σ i, X i) 0 × DifferentialForm I (Σ i, X i) 2,
      ∃ w : ∀ i, DifferentialForm I (X i) 0 × DifferentialForm I (X i) 2,
        x = ∑ i, sigmaExtEven i (w i) := by
    intro x
    refine ⟨fun i => (DifferentialForm.pullback (Sigma.mk i)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff x.1,
      DifferentialForm.pullback (Sigma.mk i)
      (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) i).contMDiff x.2), ?_⟩
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact eq_sum_sigmaExt x.1
    · rw [Prod.snd_sum]
      exact eq_sum_sigmaExt x.2
  have hc := fun i => isEvenSignatureEigenbasis_canonical (q i) (o i)
  obtain ⟨b, hb⟩ := exists_hilbertBasis_sigma_transfer (evenFormToL2 g)
    (dense_range_evenFormToL2 g oS) (fun i => evenFormToL2 (q i)) sigmaExtEven hiso horth hspan
    (fun i => evenSigBasis (q i) (o i)) (fun i => evenSigForm (q i) (o i)) (fun i => (hc i).1)
  refine ⟨b, fun p => (hb p).symm, fun p => ?_⟩
  obtain ⟨i, a⟩ := p
  have hB : ∀ j, evenSignatureOperator3 (q j) (o j)
      (Pi.single (M := fun j => DifferentialForm I (X j) 0) i (evenSigForm (q i) (o i) a).1 j,
        Pi.single (M := fun j => DifferentialForm I (X j) 2) i (evenSigForm (q i) (o i) a).2 j) =
      evenSigEigenvalue (q i) (o i) a •
        (Pi.single (M := fun j => DifferentialForm I (X j) 0) i (evenSigForm (q i) (o i) a).1 j,
          Pi.single (M := fun j => DifferentialForm I (X j) 2) i (evenSigForm (q i) (o i) a).2 j) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      exact (hc j).2 a
    · simp only [Pi.single_eq_of_ne hji]
      rw [show ((0 : DifferentialForm I (X j) 0), (0 : DifferentialForm I (X j) 2)) = 0 from rfl,
        map_zero, smul_zero]
  have hext := fun j => (pullback_evenSig_sigma g q hg o hdim j
    (sigmaExtEven i (evenSigForm (q i) (o i) a))).symm
  refine Prod.ext ?_ ?_
  · apply sigma_form_ext
    intro j
    have h1 := congrArg Prod.fst (hext j)
    refine h1.trans ?_
    change (evenSignatureOperator3 (q j) (o j)
      (DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (sigmaExtForm i (evenSigForm (q i) (o i) a).1),
       DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (sigmaExtForm i (evenSigForm (q i) (o i) a).2))).1 =
      DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (evenSigEigenvalue (q i) (o i) a • sigmaExtForm i (evenSigForm (q i) (o i) a).1)
    rw [sigmaExtForm_pullback, sigmaExtForm_pullback, hB j, DifferentialForm.pullback_smul,
      sigmaExtForm_pullback]
    rfl
  · apply sigma_form_ext
    intro j
    have h1 := congrArg Prod.snd (hext j)
    refine h1.trans ?_
    change (evenSignatureOperator3 (q j) (o j)
      (DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (sigmaExtForm i (evenSigForm (q i) (o i) a).1),
       DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (sigmaExtForm i (evenSigForm (q i) (o i) a).2))).2 =
      DifferentialForm.pullback (Sigma.mk j)
        (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) (M := X) j).contMDiff
        (evenSigEigenvalue (q i) (o i) a • sigmaExtForm i (evenSigForm (q i) (o i) a).2)
    rw [sigmaExtForm_pullback, sigmaExtForm_pullback, hB j, DifferentialForm.pullback_smul,
      sigmaExtForm_pullback]
    rfl

/-- **Additivity of the kernel dimension of `B` over a finite disjoint union.** -/
theorem kernelDimEven_sigma (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (hdim : Module.finrank ℝ E = 3) :
    kernelDimEven g (Topology.manifoldOrientationUnion hdim o) =
      ∑ i, kernelDimEven (q i) (o i) := by
  obtain ⟨b, hb⟩ := exists_isEvenSignatureEigenbasis_sigma g q hg o hdim
  rw [kernelDimEven_eq _ _ hb, spectralKernelDim_sigma _
    (fun i => (evenSigEigenvalue_fiber_finite (q i) (o i) 0).to_subtype)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (kernelDimEven_eq (q i) (o i) (isEvenSignatureEigenbasis_canonical (q i) (o i))).symm

omit [Fintype ι] [DecidableEq ι] [Nonempty H] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)] in
private theorem reducedEtaEven_eq_half {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (g' : SmoothRiemannianMetric I M) (o' : ManifoldOrientation I M 3) :
    reducedEtaEven g' o' = (etaEven g' o' + kernelDimEven g' o') / 2 := by
  have hb' := isEvenSignatureEigenbasis_canonical g' o'
  rw [reducedEtaEven_eq _ _ hb', etaEven_eq _ _ hb', kernelDimEven_eq _ _ hb']
  rfl

/-- **Additivity of the even eta invariant over a finite disjoint union**, provided the Mellin
integral defining `etaEven` converges on each component (and likewise for the reduced
invariant). -/
theorem etaEven_sigma (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (hdim : Module.finrank ℝ E = 3)
    (hm : ∀ i, MellinConvergent (signedHeatTrace (evenSigEigenvalue (q i) (o i))) ((0 + 1) / 2)) :
    etaEven g (Topology.manifoldOrientationUnion hdim o) = ∑ i, etaEven (q i) (o i) ∧
      reducedEtaEven g (Topology.manifoldOrientationUnion hdim o) =
        ∑ i, reducedEtaEven (q i) (o i) := by
  obtain ⟨b, hb⟩ := exists_isEvenSignatureEigenbasis_sigma g q hg o hdim
  have hsum : ∀ i (t : ℝ), 0 < t → Summable fun a =>
      ‖(evenSigEigenvalue (q i) (o i) a : ℂ) *
        ((Real.exp (-(evenSigEigenvalue (q i) (o i) a ^ 2) * t) : ℝ) : ℂ)‖ := by
    intro i t ht
    obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, -, hσ⟩⟩ := evenSigEigenvalue_spec (q i) (o i)
    exact summable_norm_heat_of_gap _ hc hgap hσ ht
  have heta : etaEven g (Topology.manifoldOrientationUnion hdim o) =
      ∑ i, etaEven (q i) (o i) := by
    rw [etaEven_eq _ _ hb, spectralEtaZero_sigma _ hsum hm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (etaEven_eq (q i) (o i) (isEvenSignatureEigenbasis_canonical (q i) (o i))).symm
  refine ⟨heta, ?_⟩
  rw [reducedEtaEven_eq_half, heta, kernelDimEven_sigma g q hg o hdim]
  simp_rw [reducedEtaEven_eq_half (q _) (o _)]
  push_cast
  rw [← Finset.sum_div, Finset.sum_add_distrib]

end SigmaEta

end IndexTheory
