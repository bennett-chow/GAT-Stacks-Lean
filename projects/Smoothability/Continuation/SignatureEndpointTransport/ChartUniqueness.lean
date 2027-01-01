import Continuation.SignatureEndpointTransport.Existence

/-! Uniqueness for the original chart-defined parallel section on its original domain. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem parallel_transport_unique_of_eq_at_point [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {N : ℕ} (hN : 2 ≤ N) (hγ : ContMDiff 𝓘(ℝ) I (N : ℕ∞) γ)
    {lo hi : ℝ} (V W : ∀ t, TangentSpace I (γ t))
    (hVdiff : ∀ t ∈ Icc lo hi, DifferentiableAt ℝ (chartRepAt γ V t) t)
    (hWdiff : ∀ t ∈ Icc lo hi, DifferentiableAt ℝ (chartRepAt γ W t) t)
    (hVpar : ∀ t ∈ Icc lo hi, covDerivAlong g γ V t = 0)
    (hWpar : ∀ t ∈ Icc lo hi, covDerivAlong g γ W t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc lo hi) (hagree : V t₀ = W t₀) :
    ∀ t ∈ Icc lo hi, V t = W t := by
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ :=
    hγ.of_le (by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hN))
  have hdiff (Z : ∀ t, TangentSpace I (γ t))
      (hd : ∀ t ∈ Icc lo hi, DifferentiableAt ℝ (chartRepAt γ Z t) t)
      (t : ℝ) (ht : t ∈ Icc lo hi) :
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun r => (⟨γ r, Z r⟩ : TangentBundle I M)) t :=
    mdifferentiableAt_tangentField_iff.mpr ⟨hγ₁.mdifferentiable one_ne_zero t, hd t ht⟩
  have hpar (Z : ∀ t, TangentSpace I (γ t))
      (hd : ∀ t ∈ Icc lo hi, DifferentiableAt ℝ (chartRepAt γ Z t) t)
      (hp : ∀ t ∈ Icc lo hi, covDerivAlong g γ Z t = 0)
      (t : ℝ) (ht : t ∈ Icc lo hi) :
      (LeviCivita g).derivAlongWithin γ Z (Icc lo hi) t = 0 := by
    apply (LeviCivita g).derivAlongWithin_eq_zero_mono
      ((hdiff Z hd t ht).mdifferentiableWithinAt) (subset_univ _)
    rw [← covDerivAlong_eq_native g γ Z t _ (hγ₁.mdifferentiable one_ne_zero t)]
    · exact hp t ht
    · rw [(isOpen_extChartAt_target (γ t)).interior_eq]
      exact mem_extChartAt_target (γ t)
  exact (LeviCivita g).parallel_section_eq_on_Icc_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) ht₀ hγ₁.contMDiffOn
    (fun t ht => (hdiff V hVdiff t ht).mdifferentiableWithinAt)
    (fun t ht => (hdiff W hWdiff t ht).mdifferentiableWithinAt)
    (hpar V hVdiff hVpar) (hpar W hWdiff hWpar) hagree

end DifferentialGeometry.Geometry.Riemannian.Variation
