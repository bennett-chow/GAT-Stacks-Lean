/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CoreTestTransport
import RicciFlow.Geometry.Metric.CoreAnalyticTransport
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # The actual zero-extended core test retains its Laplacian and bound -/

noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Exact equality of the actual ambient Laplacians of the original test and its
canonical zero extension through the same core map. -/
theorem laplacian_core_test_transport
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    ∀ x : U, laplacian (LeviCivita G) G q (Φ x).val =
      laplacian (LeviCivita g) g f x.val := by
  dsimp only
  classical
  let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  have heq : (fun y : V => q y.val) ∘ Φ = fun x : U => f x.val :=
    funext hq.2.2.2.1
  have hqV : ContMDiff J 𝓘(ℝ, ℝ) 2 (fun y : V => q y.val) :=
    (hq.1.of_le (by decide)).comp contMDiff_subtype_val
  intro x
  have hl := laplacian_core_eq_of_pullback_metric g G U V Φ hmetric
    (fun y : V => q y.val) x hqV.contMDiffAt
  rw [heq, laplacian_restrictOpen g U f hf x,
    laplacian_restrictOpen G V q hq.1 (Φ x)] at hl
  exact hl.symm

/-- The original global Laplacian bound also bounds the actual transported test
on the whole target, including the added region where it vanishes locally. -/
theorem abs_laplacian_core_test_transport_le
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |laplacian (LeviCivita g) g f x| ≤ A) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    ∀ y, |laplacian (LeviCivita G) G q y| ≤ A := by
  dsimp only
  classical
  let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
  have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hf hc hs
  intro y
  change |laplacian (LeviCivita G) G q y| ≤ A
  by_cases hy : y ∈ V
  · have hl := laplacian_core_test_transport g G U V Φ hmetric hf hc hs (Φ.symm ⟨y, hy⟩)
    simp only [Φ.apply_symm_apply] at hl
    exact (congrArg abs hl).trans_le (hbound (Φ.symm ⟨y, hy⟩).val)
  · have hz : y ∉ tsupport q := fun hyq => hy (hq.2.2.1 hyq)
    have heq : q =ᶠ[nhds y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const
      (LeviCivita G) G heq).1
    rw [hl, abs_zero]
    exact hA
end RicciFlow.Geometry.Metric
