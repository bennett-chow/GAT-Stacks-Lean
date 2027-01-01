/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreTestEnergy
import RicciFlow.Topology.Manifold.CoreTestSupport

/-! # Local Sobolev inequalities across the same isometric core -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Integration.ByParts
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩

/-- A local Sobolev inequality transfers to the matching target test region
with exactly its exponent and coefficients. This supplies transport, not the
geometric Sobolev producer. No lower bound on volume is added. -/
theorem sobolev_inequality_on_core_image
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {S : Set M} {T : Set N} (hT : T ⊆ V)
    (hback : ∀ y : V, y.val ∈ T → (Φ.symm y).val ∈ S)
    {p α A B : ℝ} (hp : 0 < p)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ S →
      (∫ x, |f x| ^ p ∂riemannianVolumeMeasure I M g) ^ α ≤
        A * ((∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
          ∂riemannianVolumeMeasure I M g) +
          B * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g)) :
    ∀ q : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ q → HasCompactSupport q → tsupport q ⊆ T →
      (∫ y, |q y| ^ p ∂riemannianVolumeMeasure J N G) ^ α ≤
        A * ((∫ y, G.inner y (gradientFun G q y) (gradientFun G q y)
          ∂riemannianVolumeMeasure J N G) +
          B * ∫ y, q y ^ 2 ∂riemannianVolumeMeasure J N G) := by
  intro q hq hqc hqs
  have hqV : tsupport q ⊆ V := hqs.trans hT
  have hinv := Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric
  let f := (Subtype.val : U → M).extend (fun x : U => q (Φ x).val) 0
  have hf := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport
    V U Φ.symm hq hqc hqV
  have hfs : tsupport f ⊆ S :=
    RicciFlow.Topology.Manifold.core_test_transport_support_subset V U Φ.symm hqc hqV hqs hback
  have hpow := integral_abs_rpow_core_test_transport G g V U Φ.symm hinv hq hqc hqV hp
  have henergy := integral_gradient_energy_core_test_transport G g V U Φ.symm hinv hq hqc hqV
  have htwo := integral_abs_rpow_core_test_transport G g V U Φ.symm hinv hq hqc hqV
    (by norm_num : (0 : ℝ) < 2)
  simp only [Real.rpow_two, sq_abs] at htwo
  have hh := hsob f hf.1 hf.2.1 hfs
  have hss : Φ.symm.symm = Φ := by ext x; rfl
  rw [hss] at hpow henergy htwo
  dsimp only [f] at hh
  rw [hpow, henergy, htwo] at hh
  exact hh

end RicciFlow.Geometry.Metric
