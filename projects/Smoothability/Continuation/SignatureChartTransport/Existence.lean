import Continuation.SignatureChartTransport.FixedEquation
import Continuation.SignatureEndpointTransport.All

/-! Existence for the original fixed-chart parallel equation from the actual metric connection. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_parallel_transport_on_Ioo_contMDiffOn [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    {N : ℕ} (hN : 2 ≤ N) {U : Set ℝ} (hU_open : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (N : ℕ∞) γ U)
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hIcc_sub_U : Icc a b ⊆ U)
    (hsrc : ∀ t ∈ Icc a b, γ t ∈ (chartAt H α).source)
    (hα₀ : α = γ t₀) (v₀ : TangentSpace I (γ t₀)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V t₀ = v₀ ∧
      (∀ t ∈ Ioo a b, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) ∧
      (∀ t ∈ Ioo a b, covDerivAlong g γ V t = 0) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (chartRepAt (I := I) γ V t₀)
        (-chartChristoffelContraction g α (deriv (chartCurve (I := I) α γ) t)
          (chartRepAt (I := I) γ V t₀ t) (chartCurve (I := I) α γ t)) (Icc a b) t) := by
  have h1 : (1 : ℕ∞ω) ≤ (N : ℕ∞) := by exact_mod_cast (one_le_two.trans hN)
  have hγ1 := hγ.of_le h1
  have hdγ (t : ℝ) (ht : t ∈ Icc a b) : MDifferentiableAt 𝓘(ℝ) I γ t :=
    ((hγ1 t (hIcc_sub_U ht)).contMDiffAt
      (hU_open.mem_nhds (hIcc_sub_U ht))).mdifferentiableAt one_ne_zero
  obtain ⟨T, hi, hd, hp⟩ := (LeviCivita g).exists_differentiable_parallel_transport_on_Icc_of_local
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) ht₀
    (hγ1.mono hIcc_sub_U)
  have hnhds (t : ℝ) (ht : t ∈ Ioo a b) : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  refine ⟨fun t => T t v₀, hi v₀, ?_, ?_, ?_⟩
  · intro t ht
    exact (mdifferentiableAt_tangentField_iff.mp
      ((hd v₀ t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt (hnhds t ht))).2
  · intro t ht
    have hx : extChartAt I (γ t) (γ t) ∈
        interior ((extChartAt I (γ t)).target : Set E) := by
      rw [(isOpen_extChartAt_target (γ t)).interior_eq]
      exact mem_extChartAt_target (γ t)
    rw [covDerivAlong_eq_native g γ (fun r => T r v₀) t hx (hdγ t ⟨ht.1.le, ht.2.le⟩)]
    have hset : Icc a b =ᶠ[𝓝 t] univ := by
      filter_upwards [hnhds t ht] with r hr
      exact propext ⟨fun _ => mem_univ r, fun _ => hr⟩
    rw [← (LeviCivita g).derivAlongWithin_congr_set (γ := γ)
      (Z := fun r => T r v₀) hset]
    exact hp v₀ t ⟨ht.1.le, ht.2.le⟩
  · intro t ht
    have hy : extChartAt I α (γ t) ∈ interior ((extChartAt I α).target : Set E) := by
      rw [(isOpen_extChartAt_target α).interior_eq]
      exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hsrc t ht)
    have h := hasDerivWithinAt_fixed_chart_of_parallel g α (hsrc t ht) hy (hdγ t ht)
      (uniqueDiffOn_Icc hab t ht) (hd v₀ t ht) (hp v₀ t ht)
    subst α
    exact h

end DifferentialGeometry.Geometry.Riemannian.Variation
