/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalCorrection
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# A genuine coefficient collar for the original normed model

One geometric atlas supplies one coefficient sequence and cutoff for every
finite truncation order. Both the differential residual and its actual
original-volume correction are regular on an open neighborhood of the whole
original closed endpoint slab. No evolution equation outside that slab is
assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- Any prescribed compact coefficient collar contains an open interval
around the original closed slab on which one genuine normal coefficient
sequence produces the actual causal Cq residual and actual Cq correction
for every order satisfying q < N - dim/2. The geometric atlas witness is
retained, and the correction integrates over the original slab itself. -/
theorem exists_intrinsic_normal_coefficient_collar
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {O₀ : Set ℝ} (hO₀ : IsOpen O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    {a z c d : ℝ} (haz : a < z) (hca : c < a) (hzd : z < d) (hcd : Icc c d ⊆ O₀) :
    ∃ u v : ℝ, c < u ∧ u < a ∧ z < v ∧ v < d ∧
      ∃ ψ : ℕ → ℝ × (M × M) → ℝ, ∃ D : Set (ℝ × (M × M)), ∃ ρ : ℝ,
        0 < ρ ∧ (∀ t ∈ Ioo u v, ∀ x : M, (t, x, x) ∈ D ∧ ψ 0 (t, x, x) = 1) ∧
        (∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          ∃ A : NormalParametrixAtlas
            (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
            (fun t => modelChangeMetric e (g t)) Q O₀ (Ioo u v),
              ψ = A.coefficients ∧ D = A.domain ∧ ρ = A.radius) ∧
        ∀ q N : ℕ, (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 →
          ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) q
            (Function.uncurry (intrinsicNormalResidual g Q ψ D ρ N))
            ((Ioo u v ×ˢ univ) ×ˢ (Ioo u v ×ˢ univ)) ∧
          ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) q
            (Function.uncurry (intrinsicNormalResidualResolvent q₀ g Q ψ D ρ N a z))
            ((Ioo u v ×ˢ univ) ×ˢ (Ioo u v ×ˢ univ)) := by
  let u := (c + a) / 2
  let v := (z + d) / 2
  have hcu : c < u := by dsimp [u]; linarith
  have hua : u < a := by dsimp [u]; linarith
  have hzv : z < v := by dsimp [v]; linarith
  have hvd : v < d := by dsimp [v]; linarith
  have huv : Icc u v ⊆ O₀ := fun t ht =>
    hcd ⟨hcu.le.trans ht.1, ht.2.trans hvd.le⟩
  have hJ : Icc a z ⊆ Ioo u v := fun t ht =>
    ⟨hua.trans_le ht.1, ht.2.trans_lt hzv⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (O₀ ×ˢ univ) :=
    (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hG := modelChangeMetric_contMDiffOn e g O₀ hg
  obtain ⟨A⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ F) G hO₀ hG Q hQJ huv
  refine ⟨u, v, hcu, hua, hzv, hvd, A.coefficients, A.domain, A.radius,
    A.radius_pos, A.diagonal, ⟨e, A, rfl, rfl, rfl⟩, ?_⟩
  intro q N hN
  have hR := intrinsicNormalResidual_contMDiffOn_of_modelAtlas e
    (stdOrthonormalBasis ℝ F) g hO₀ isOpen_Ioo hg Q hQ A hN
  refine ⟨hR, ?_⟩
  exact (intrinsicNormalResidualResolvent_ambient_regular q₀ g hO₀ isOpen_Ioo
    ordConnected_Ioo hg Q A.coefficients A.domain A.radius N q hR haz.le hJ
    (Ioo_subset_Icc_self.trans huv)).1

end HeatParametrix
