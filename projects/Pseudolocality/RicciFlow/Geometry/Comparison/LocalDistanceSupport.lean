/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import RicciFlow.Geometry.Comparison.ReferenceLocalDoubling

/-! # Actual local distance supports under a local Ricci lower bound -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A smooth upper support for the actual reference distance, with a local
Ricci bound only on the original ball. The metric and tangent norm instances
are constructed from the supplied complete reference metric. -/
theorem reference_local_distance_support
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    {κ R : ℝ} (hκ : 0 ≤ κ) (o x : M)
    (hox : o ≠ x) (hx : x ∈ riemannianBallOf g o R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R) (-κ)) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧
      ρ x = (riemannianEDistOf g o x).toReal ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ≤ ρ y) ∧
      g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
      laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (riemannianEDistOf g o x).toReal +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hnorm : IsMetricNorm (I := I) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g z v
  have hfin : riemannianEDist I o x ≠ ⊤ := by
    exact ne_top_of_lt (lt_of_lt_of_le hx le_top)
  have hR : (riemannianEDist I o x).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx
  have hRic' : 0 < Module.finrank ℝ E - 1 →
      ∀ y ∈ Metric.eball o (ENNReal.ofReal R), ∀ v : TangentSpace I y,
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ ^ 2) * g.inner y v v ≤
          ricciTensor g y v v := by
    intro hdNat y hy v
    have hd : (1 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ) := by
      exact_mod_cast (Nat.succ_le_of_lt hdNat)
    have hv := metric_inner_self_nonneg g y v
    have hyball : y ∈ riemannianBallOf g o R := by
      change edist y o < ENNReal.ofReal R at hy
      rw [edist_comm, IsRiemannianManifold.out (I := I)] at hy
      exact hy
    have hr := hRic y hyball v
    rw [Real.sq_sqrt hκ]
    nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg hκ hv)]
  obtain ⟨tail, _, hρ, heq, hupper, _, _, hgrad, hlap⟩ :=
    exists_calabiData_lt g hnorm (Real.sqrt κ) (Real.sqrt_nonneg κ) hRic' hox hfin hR
  exact ⟨_, hρ, heq, hupper, hgrad, hlap⟩

end RicciFlow.Geometry.Comparison
