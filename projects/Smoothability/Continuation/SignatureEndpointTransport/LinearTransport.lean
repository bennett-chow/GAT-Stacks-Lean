import Continuation.SignatureEndpointTransport.ChosenSection

/-! Linearity and invertibility of the original chosen endpoint transport. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The literal chosen section agrees on the retained interval with actual invertible
native parallel transport. No claim about the arbitrary outside-interval choices is made. -/
theorem parallelTransportSectionOnIcc_eq_transport [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {L : ℝ} (hL : 0 < L) :
    ∃ T : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t),
      ∀ v, ∀ t ∈ Icc (0 : ℝ) L, parallelTransportSectionOnIcc g γ hγ hL v t = T t v := by
  have h₀ : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := hγ.of_le (by norm_num)
  obtain ⟨T, hi, hd, hp⟩ :=
    (LeviCivita g).exists_differentiable_parallel_transport_on_Icc_of_local
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ₁.contMDiffOn
  refine ⟨T, fun v => ?_⟩
  apply (LeviCivita g).parallel_section_eq_on_Icc_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ₁.contMDiffOn
    (fun t ht =>
      (parallelTransportSectionOnIcc_mdifferentiableAt g γ hγ hL v ht).mdifferentiableWithinAt)
    (hd v)
    (fun t ht => parallelTransportSectionOnIcc_native_parallel g γ hγ hL v ht) (hp v)
  rw [parallelTransportSectionOnIcc_initial, hi]

theorem parallelTransportSectionOnIcc_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v w : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) :
    parallelTransportSectionOnIcc (I := I) g γ hγ hL (v + w) t =
      parallelTransportSectionOnIcc (I := I) g γ hγ hL v t +
        parallelTransportSectionOnIcc (I := I) g γ hγ hL w t := by
  obtain ⟨T, hT⟩ := parallelTransportSectionOnIcc_eq_transport g γ hγ hL
  rw [hT (v + w) t ht, hT v t ht, hT w t ht, map_add]

theorem parallelTransportSectionOnIcc_smul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (c : ℝ) (v : TangentSpace I (γ 0))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) L) :
    parallelTransportSectionOnIcc (I := I) g γ hγ hL (c • v) t =
      c • parallelTransportSectionOnIcc (I := I) g γ hγ hL v t := by
  obtain ⟨T, hT⟩ := parallelTransportSectionOnIcc_eq_transport g γ hγ hL
  rw [hT (c • v) t ht, hT v t ht, map_smul]

noncomputable def parallelTransportLinearMapOnIcc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) :
    TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ L) where
  toFun v := parallelTransportSectionOnIcc (I := I) g γ hγ hL v L
  map_add' v w := parallelTransportSectionOnIcc_add (I := I) g γ hγ hL v w
    ⟨le_of_lt hL, le_rfl⟩
  map_smul' c v := parallelTransportSectionOnIcc_smul (I := I) g γ hγ hL c v
    ⟨le_of_lt hL, le_rfl⟩

@[simp]
theorem parallelTransportLinearMapOnIcc_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v : TangentSpace I (γ 0)) :
    parallelTransportLinearMapOnIcc (I := I) g γ hγ hL v =
      parallelTransportSectionOnIcc (I := I) g γ hγ hL v L :=
  rfl

theorem parallelTransportLinearMapOnIcc_injective [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) :
    Function.Injective (parallelTransportLinearMapOnIcc (I := I) g γ hγ hL) := by
  obtain ⟨T, hT⟩ := parallelTransportSectionOnIcc_eq_transport g γ hγ hL
  intro v w hvw
  apply (T L).injective
  rw [← hT v L ⟨hL.le, le_rfl⟩, ← hT w L ⟨hL.le, le_rfl⟩]
  exact hvw

theorem parallelTransportLinearMapOnIcc_surjective [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) :
    Function.Surjective (parallelTransportLinearMapOnIcc (I := I) g γ hγ hL) := by
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)]
  exact parallelTransportLinearMapOnIcc_injective (I := I) g γ hγ hL

noncomputable def parallelTransportLinearEquivOnIcc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) :
    TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ L) :=
  LinearEquiv.ofBijective (parallelTransportLinearMapOnIcc (I := I) g γ hγ hL)
    ⟨parallelTransportLinearMapOnIcc_injective (I := I) g γ hγ hL,
      parallelTransportLinearMapOnIcc_surjective (I := I) g γ hγ hL⟩

@[simp]
theorem parallelTransportLinearEquivOnIcc_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v : TangentSpace I (γ 0)) :
    parallelTransportLinearEquivOnIcc (I := I) g γ hγ hL v =
      parallelTransportSectionOnIcc (I := I) g γ hγ hL v L :=
  rfl

noncomputable def parallelTransportLinearEquivBetween [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) :
    TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ b) := by
  have hshift : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) (fun s ↦ γ (s + a)) :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  exact parallelTransportLinearEquivOnIcc (I := I) g (fun s ↦ γ (s + a))
    hshift (sub_pos.mpr hab)

theorem parallelTransportLinearEquivBetween_zero_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {t : ℝ} (ht : 0 < t) (v : TangentSpace I (γ 0)) :
    parallelTransportLinearEquivBetween (I := I) g γ hγ ht v =
      parallelTransportSectionOnIcc (I := I) g γ hγ ht v t := by
  let δ : ℝ → M := fun s => γ (s + 0)
  have hδ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) δ :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  have hδγ : δ = γ := by
    funext s
    simp [δ]
  let w : TangentSpace I (δ 0) := v
  have hvw : HEq w v := by
    rfl
  have hleft : HEq (parallelTransportLinearEquivBetween (I := I) g γ hγ ht v)
      (parallelTransportSectionOnIcc (I := I) g δ hδ ht w t) := by
    unfold parallelTransportLinearEquivBetween
    have hshift : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) (fun s => γ (s + 0)) :=
      hγ.comp (contMDiff_id.add contMDiff_const)
    have hpos : 0 < t - 0 := sub_pos.mpr ht
    have happly := parallelTransportLinearEquivOnIcc_apply
      (I := I) g (fun s => γ (s + 0)) hshift hpos v
    have hsec := parallelTransportSectionOnIcc_heq_of_eq
      (I := I) g (γ := fun s => γ (s + 0)) (δ := δ)
      rfl hshift hδ (sub_zero t) hpos ht v w (by rfl) (sub_zero t)
    have happly_heq : HEq
        ((parallelTransportLinearEquivOnIcc
          (I := I) g (fun s => γ (s + 0)) hshift hpos) v)
        (parallelTransportSectionOnIcc
          (I := I) g (fun s => γ (s + 0)) hshift hpos v (t - 0)) := by
      rw [happly]
    exact happly_heq.trans hsec
  have hright := parallelTransportSectionOnIcc_heq_of_eq
    (I := I) g hδγ hδ hγ rfl ht ht w v hvw (s := t) (t := t) rfl
  exact eq_of_heq (hleft.trans hright)

end DifferentialGeometry.Geometry.Riemannian.Variation
