/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactAdjointPairing
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeCompactTests
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Integrated compact-test adjoint pairings on noncompact manifolds -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The signed heat-adjoint pairing integrates exactly to its original
endpoint values. Smooth compact spatial support yields all needed spacetime
integrability and continuity. The adjoint factor may have noncompact support. -/
theorem integral_heat_adjoint_pairing_of_compact_support
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {u v : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (U ×ˢ univ))
    {K : Set M} (hK : IsCompact K) (hzero : ∀ t ∈ U, ∀ x ∉ K, u t x = 0)
    (hvadjoint : ∀ t ∈ U, ∀ x : M, HasDerivAt (fun r => v r x)
      (-laplacian (LeviCivita (g t)) (g t) (v t) x -
        (1 / 2) * traceTimeDerivMetric I g t x * v t x) t)
    {a b : ℝ} (hab : a ≤ b) (hKU : Icc a b ⊆ U) :
    (∫ p, (deriv (fun r => u r p.2) p.1 -
      laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2) * v p.1 p.2
      ∂riemannianSpacetimeMeasure q g a b) =
      (∫ x, u b x * v b x ∂riemannianMeasureFamily g b) -
      ∫ x, u a x * v a x ∂riemannianMeasureFamily g a := by
  let F (t : ℝ) (x : M) := (deriv (fun r => u r x) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x) * v t x
  have hdt : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => u r p.2) p.1) (U ×ˢ univ) := by
    intro p hp
    exact (timeDeriv_smoothAt (hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp))
      (m := (∞ : WithTop ℕ∞)) (by simp)).contMDiffWithinAt
  have hF : ContinuousOn (Function.uncurry F) (U ×ˢ univ) :=
    ((hdt.sub (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
      g hg hu)).mul hv).continuousOn
  have hFzero : ∀ t ∈ U, ∀ x ∉ K, F t x = 0 := by
    intro t ht x hx
    have htzero : (fun r => u r x) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset (hU.mem_nhds ht) (fun r hr => hzero r hr x hx)
    have hxzero : u t =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx)
        (fun y hy => hzero t ht y hy)
    have hΔ := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t))
      (g t) hxzero).1
    dsimp only [F]
    rw [htzero.deriv_eq, deriv_const, hΔ, sub_self, zero_mul]
  apply integral_riemannianSpacetimeMeasure_eq_sub_of_hasDerivAt q g hU hg hab hKU
    (hF.mono (Set.prod_mono hKU Subset.rfl)) hK (fun t ht => hFzero t (hKU ht))
  intro t ht
  exact integral_mul_hasDerivAt_of_adjoint_heat_of_compact_support hU (hKU ht) g
    (chartGramMatrix_joint_contMDiffOn g U hg) hu hv hK hzero (hvadjoint t (hKU ht))
end DifferentialGeometry.Analysis.Parabolic
