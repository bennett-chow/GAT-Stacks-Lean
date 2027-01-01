import Continuation.SignatureEndpointTransport.ChartUniqueness

/-! The original chosen chart parallel section, with its literal choice producer. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def parallelTransportSectionOnIcc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0)) :
    ∀ t, TangentSpace I (γ t) :=
  Classical.choose (exists_parallel_transport_on_Icc (I := I) g γ le_rfl hγ hL v₀)

@[simp]
theorem parallelTransportSectionOnIcc_initial [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0)) :
    parallelTransportSectionOnIcc (I := I) g γ hγ hL v₀ 0 = v₀ :=
  (Classical.choose_spec
    (exists_parallel_transport_on_Icc (I := I) g γ le_rfl hγ hL v₀)).1

theorem parallelTransportSectionOnIcc_differentiableAt [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) γ (parallelTransportSectionOnIcc (I := I) g γ hγ hL v₀) t) t :=
  (Classical.choose_spec
    (exists_parallel_transport_on_Icc (I := I) g γ le_rfl hγ hL v₀)).2.1 t ht

theorem parallelTransportSectionOnIcc_covDerivAlong [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) :
    covDerivAlong (I := I) g γ
      (parallelTransportSectionOnIcc (I := I) g γ hγ hL v₀) t = 0 :=
  (Classical.choose_spec
    (exists_parallel_transport_on_Icc (I := I) g γ le_rfl hγ hL v₀)).2.2 t ht

theorem parallelTransportSectionOnIcc_heq_of_eq [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {γ δ : ℝ → M}
    (hγδ : γ = δ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) δ)
    {L K : ℝ} (hLK : L = K) (hL : 0 < L) (hK : 0 < K)
    (v : TangentSpace I (γ 0)) (w : TangentSpace I (δ 0))
    (hvw : HEq v w) {s t : ℝ} (hst : s = t) :
    HEq (parallelTransportSectionOnIcc (I := I) g γ hγ hL v s)
      (parallelTransportSectionOnIcc (I := I) g δ hδ hK w t) := by
  subst δ
  subst K
  subst t
  have hvw' : v = w := eq_of_heq hvw
  subst w
  rfl

theorem parallelTransportSectionOnIcc_eq_of_mem [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (v₀ : TangentSpace I (γ 0)) {t : ℝ}
    (htL : t ∈ Set.Icc (0 : ℝ) L) (htK : t ∈ Set.Icc (0 : ℝ) K) :
    parallelTransportSectionOnIcc (I := I) g γ hγ hL v₀ t =
      parallelTransportSectionOnIcc (I := I) g γ hγ hK v₀ t := by
  let V := parallelTransportSectionOnIcc (I := I) g γ hγ hL v₀
  let W := parallelTransportSectionOnIcc (I := I) g γ hγ hK v₀
  apply parallel_transport_unique_of_eq_at_point (I := I) g γ le_rfl hγ V W
      (lo := 0) (hi := t)
  · intro s hs
    exact parallelTransportSectionOnIcc_differentiableAt
      (I := I) g γ hγ hL v₀ ⟨hs.1, hs.2.trans htL.2⟩
  · intro s hs
    exact parallelTransportSectionOnIcc_differentiableAt
      (I := I) g γ hγ hK v₀ ⟨hs.1, hs.2.trans htK.2⟩
  · intro s hs
    exact parallelTransportSectionOnIcc_covDerivAlong
      (I := I) g γ hγ hL v₀ ⟨hs.1, hs.2.trans htL.2⟩
  · intro s hs
    exact parallelTransportSectionOnIcc_covDerivAlong
      (I := I) g γ hγ hK v₀ ⟨hs.1, hs.2.trans htK.2⟩
  · exact ⟨le_rfl, htL.1⟩
  · simp [V, W]
  · exact ⟨htL.1, le_rfl⟩

theorem parallelTransportSectionOnIcc_mdifferentiableAt [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) :
    MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun s => (⟨γ s, parallelTransportSectionOnIcc g γ hγ hL v₀ s⟩ : TangentBundle I M)) t :=
  mdifferentiableAt_tangentField_iff.mpr
    ⟨hγ.mdifferentiable (by norm_num) t,
      parallelTransportSectionOnIcc_differentiableAt g γ hγ hL v₀ ht⟩

/-- The literal chosen chart section is parallel for the original native connection. -/
theorem parallelTransportSectionOnIcc_native_parallel [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) :
    (LeviCivita g).derivAlongWithin γ (parallelTransportSectionOnIcc g γ hγ hL v₀)
      (Icc 0 L) t = 0 := by
  apply (LeviCivita g).derivAlongWithin_eq_zero_mono
    ((parallelTransportSectionOnIcc_mdifferentiableAt g γ hγ hL v₀ ht).mdifferentiableWithinAt)
    (subset_univ _)
  rw [← covDerivAlong_eq_native g γ _ t _ (hγ.mdifferentiable (by norm_num) t)]
  · exact parallelTransportSectionOnIcc_covDerivAlong g γ hγ hL v₀ ht
  · rw [(isOpen_extChartAt_target (γ t)).interior_eq]
    exact mem_extChartAt_target (γ t)

end DifferentialGeometry.Geometry.Riemannian.Variation
