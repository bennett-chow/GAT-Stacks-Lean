/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPullback
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Uniform comparison of the initial Laplacian on the entire original closed slice -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- On the full rows, taking the Laplacian of a transplanted compact seed differs
uniformly by a vanishing amount from transplanting its limit Laplacian. -/
theorem closedTangent_compact_seed_laplacian_comparison
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hin : ∀ i, Injective (e i))
    (conv : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (φ : M → ℝ) (smooth : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ) (compact : HasCompactSupport φ)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z, |laplacian (LeviCivita (G i)) (G i) ((e i).extend φ 0) z -
      (e i).extend (laplacian (LeviCivita g) g φ) 0 z| < ε := by
  let m i := localPullMetric (G i) (e i) (he i)
  let J := Icc (0 : ℝ) 1
  have jets (D : Set M) (hD : IsCompact D) (k : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ o, ∀ i ≥ o, ∀ t ∈ J, metricDerivNormSupOn D k (m i) g g < η := by
    obtain ⟨o,ho⟩ := conv D hD k η hη
    exact ⟨o,fun i hi _ _ => ho i hi⟩
  have op := eventually_compact_scalar_operator_error_le g (fun i _ => m i) (fun _ => g)
    (S := J) isCompact_Icc (uniqueDiffOn_Icc zero_lt_one) jets
    (g.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ => φ)
    (smooth.comp contMDiff_snd).contMDiffOn compact (half_pos pos)
  filter_upwards [op] with i hi z
  let ψ := (e i).extend φ 0
  have hψ := closedLine_compact_chart_seed_smooth (e i) (he i) (hin i) smooth compact
  by_cases inside : z ∈ range (e i)
  · obtain ⟨x,rfl⟩ := inside
    have pull := laplacian_localPull_cross_model (G i) (e i) (he i) ψ hψ x
    rw [show ψ ∘ e i = φ from Function.extend_comp (hin i) φ 0] at pull
    rw [← pull,(hin i).extend_apply]
    by_cases hx : x ∈ tsupport φ
    · exact ((hi 0 (left_mem_Icc.mpr zero_le_one) x hx).1).trans_lt (half_lt_self pos)
    · have zero := notMem_tsupport_iff_eventuallyEq.mp hx
      rw [(laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (m i)) (m i) zero).1,
        (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g zero).1]
      simpa using pos
  · have outside : z ∉ tsupport ψ := by
      rw [show tsupport ψ = e i '' tsupport φ from
        compact.tsupport_extend_zero (he i).contMDiff.continuous (hin i)]
      exact fun hz => inside (image_subset_range _ _ hz)
    have zero := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (G i)) (G i)
      (notMem_tsupport_iff_eventuallyEq.mp outside)
    rw [zero.1,Function.extend_apply' _ _ _ inside]
    simpa using pos

end RicciFlow.VolumeDichotomy
