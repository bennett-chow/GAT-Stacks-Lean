/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScaledTimeChangedDistanceSupport
import RicciFlow.Analysis.Parabolic.LiYau.DistanceComparison
import DifferentialGeometry.Geometry.Comparison.DistanceFamily

/-! # Quadratic comparison on a complete time-changed Ricci flow -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- The actual complete Ricci flow supplies all distance supports for the
quadratic comparison. No boundedness of the unknown or drift is imposed. -/
theorem quadratic_subsolution_le_time_change_at_regular_top
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) (hτc : Continuous τ)
    {T K A : ℝ} (hT : 0 ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hcarrier : MapsTo τ (Icc 0 T) D.carrier)
    (hregular : MapsTo τ (Ioc 0 T) D.regular)
    (hτ : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioc 0 T, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioc 0 T, ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (V : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x, A < u t x →
      8 * (Module.finrank ℝ E : ℝ) * t *
        (deriv (fun s => u s x) t -
          laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x +
          2 * (S.base.metric (τ t)).inner x (V t x)
            (gradientFun (S.base.metric (τ t)) (u t) x)) ≤
      8 * (Module.finrank ℝ E : ℝ) * u t x - (u t x) ^ 2 -
        4 * t * u t x * (S.base.metric (τ t)).inner x (V t x) (V t x))
    (hinit : ∀ x, u 0 x ≤ 0) (O : M) :
    u T O ≤ max A (8 * (Module.finrank ℝ E : ℝ)) := by
  let G := timeChangedFlowG S τ
  let d := fun t x => (riemannianEDistOf (G.metric t) O x).toReal
  have hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc 0 T)
      (fun t x => Tensor0SBundle.metricTensorField (G.metric t) x) :=
    tensor0SFamilyContinuousOnSet.comp_time hS.smoothMetric.metricTensor_cont hτc hcarrier
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)) :=
    ENNReal.continuousOn_toReal.comp
      (continuousOn_riemannianEDistOf G.metric ordConnected_Icc hg hcomplete O)
      (fun p _ => riemannianEDistOf_ne_top _ O p.2)
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  apply RicciFlow.Analysis.Parabolic.quadratic_subsolution_le_of_distance_supports
    G V hT (Nat.cast_nonneg (Module.finrank ℝ E - 1)) hnpos hK hA d O
    (by simp only [d, riemannianEDistOf_self, ENNReal.toReal_zero]) hd
  · intro R _
    obtain ⟨A, hA, hcover⟩ := exists_compact_riemannianEDistOf_le_of_isCompact
      G.metric hg isCompact_Icc Set.Subset.rfl hcomplete O R
    refine ⟨A, hA, ?_⟩
    intro t ht x hx
    by_contra hnot
    apply hx (hcover t ht x _)
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (G.metric t) O x)]
    exact ENNReal.ofReal_le_ofReal (not_le.mp hnot).le
  · intro t ht x hx
    obtain ⟨ψ, he, hup, htime, hspace, hgrad, hnorm, hop⟩ :=
      exists_scaled_time_changed_distance_support S hS τ ht.1 le_rfl
        (hτ t ht) (hspeed t ht) (hregular ht) (hcomplete t ⟨ht.1.le, ht.2⟩)
        hn hK (hRic t ht) O x hx
    exact ⟨ψ, he, hup, htime.differentiableWithinAt, hspace, hgrad, hnorm, hop⟩
  · exact hu
  · exact fun t ht x => (hut t ht x).differentiableWithinAt
  · exact hus
  · intro t ht x hx
    have he : parabolicOperatorWithDrift G t (fun s y => (-2 : ℝ) • V s y) u t x =
        deriv (fun s => u s x) t -
          laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x +
          2 * (S.base.metric (τ t)).inner x (V t x)
            (gradientFun (S.base.metric (τ t)) (u t) x) := by
      rw [parabolicOperatorWithDrift_eq,
        (hut t ht x).derivWithin ((uniqueDiffOn_Icc ht.1) t ⟨ht.1.le, le_rfl⟩)]
      simp only [heatOperatorWithDrift, driftTerm, gradientAt, laplacianAt, G,
        timeChangedFlowG, SolutionFamily.connection,
        LeviCivita_eq_leviCivitaConnectionOfMetric, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact hPu t ht x hx
  · exact hinit

end RicciFlow.Geometry.Flow
