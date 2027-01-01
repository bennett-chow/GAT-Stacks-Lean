import Continuation.SignatureChartConnection.All
import Continuation.SignatureEndpointTransport.Transport

/-! Actual transport satisfies the original chart ODE, including its endpoint germs. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_parallel_chart_section_on_Icc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) {L : ℝ} (hL : 0 < L)
    (v : TangentSpace I (γ 0)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V 0 = v ∧
      (∀ t ∈ Icc 0 L, DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      ∀ t ∈ Icc 0 L, covDerivAlong g γ V t = 0 := by
  have h₀ : (0 : ℝ) ∈ Icc (-1) (L + 1) := by constructor <;> linarith
  obtain ⟨T, hi, hd, hp⟩ := (LeviCivita g).exists_differentiable_parallel_transport_on_Icc_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) h₀ hγ.contMDiffOn
  have hsub {t : ℝ} (ht : t ∈ Icc 0 L) : t ∈ Icc (-1) (L + 1) := by
    constructor <;> linarith [ht.1, ht.2]
  have hnhds {t : ℝ} (ht : t ∈ Icc 0 L) : Icc (-1) (L + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨fun t => T t v, hi v, ?_, ?_⟩
  · intro t ht
    exact (mdifferentiableAt_tangentField_iff.mp
      ((hd v t (hsub ht)).mdifferentiableAt (hnhds ht))).2
  · intro t ht
    have hx : extChartAt I (γ t) (γ t) ∈
        interior ((extChartAt I (γ t)).target : Set E) := by
      rw [(isOpen_extChartAt_target (γ t)).interior_eq]
      exact mem_extChartAt_target (γ t)
    rw [covDerivAlong_eq_native g γ (fun r => T r v) t hx
      (hγ.mdifferentiable one_ne_zero t)]
    have hset : Icc (-1) (L + 1) =ᶠ[𝓝 t] univ := by
      filter_upwards [hnhds ht] with r hr
      simp only [hr, mem_univ]
    rw [← (LeviCivita g).derivAlongWithin_congr_set hset]
    exact hp v t (hsub ht)

/-- The original chart-ODE existence statement, with its original domain. -/
theorem exists_parallel_transport_on_Icc [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {N : ℕ} (hN : 2 ≤ N) (hγ : ContMDiff 𝓘(ℝ) I (N : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v₀ : TangentSpace I (γ 0)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) L, DifferentiableAt ℝ (chartRepAt γ V t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) L, covDerivAlong g γ V t = 0) := by
  apply exists_parallel_chart_section_on_Icc g _ hL v₀
  exact hγ.of_le (by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hN))

end DifferentialGeometry.Geometry.Riemannian.Variation
