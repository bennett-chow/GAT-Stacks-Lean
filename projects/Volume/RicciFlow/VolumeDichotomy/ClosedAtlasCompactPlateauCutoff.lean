/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAtlasCompleteMetric
import RicciFlow.VolumeDichotomy.ClosedRegularSliceAtlasCutoff
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Compact spatial cutoffs on the part of the regular atlas retained by a radius cutoff

Every compact set is covered by finitely many unit balls of the enlarged metric.
Finite-radius closed balls of that complete metric are compact. Smoothing the
distance to the compact set therefore works across all of its components. On
the retained plateau the derivative bound uses the original slice norm.
-/
noncomputable section
open Bundle Filter Function Manifold Set Topology TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy

private theorem compact_set_tube_has_compact_support
    {M : Type*} [EMetricSpace M] (K : Set M) (hK : IsCompact K)
    (balls : ∀ z : M, ∀ r : ℝ, IsCompact (Metric.closedEBall z (ENNReal.ofReal r)))
    {r : ℝ} (hr : 0 < r) (χ : M → ℝ)
    (away : ∀ x, ENNReal.ofReal r ≤ Metric.infEDist x K → χ x = 0) : HasCompactSupport χ := by
  classical
  obtain ⟨S, cover⟩ := hK.elim_finite_subcover (fun z : M => Metric.eball z 1)
    (fun _ => Metric.isOpen_eball)
    (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_eball_self zero_lt_one⟩)
  apply HasCompactSupport.of_support_subset_isCompact
    (S.isCompact_biUnion fun z _ => balls z (r + 1))
  intro x hx
  have near : Metric.infEDist x K < ENNReal.ofReal r := lt_of_not_ge fun h => hx (away x h)
  obtain ⟨y, hy, dxy⟩ := Metric.infEDist_lt_iff.mp near
  obtain ⟨z, hz⟩ := mem_iUnion.mp (cover hy)
  obtain ⟨inS, dyz⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨inS, ?_⟩⟩
  rw [Metric.mem_closedEBall, ENNReal.ofReal_add hr.le zero_le_one, ENNReal.ofReal_one]
  exact (edist_triangle x y z).trans (add_le_add dxy.le (Metric.mem_eball.mp dyz).le)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- For any compact set and any positive length scale, use one compactly
supported cutoff equal to one on that set. Its slope on the unit plateau is
bounded by a universal constant divided by the length scale. -/
theorem closedAtlas_compact_cutoff_on_plateau
    {Y : Type*} [PseudoEMetricSpace Y] [CompleteSpace Y] (e : M → Y) (he : IsEmbedding e)
    (g : SmoothRiemannianMetric I M)
    (contract : ∀ x y, edist (e x) (e y) ≤ riemannianEDistOf g x y)
    (β : M → ℝ) (sβ : ContMDiff I 𝓘(ℝ) ∞ β) (upper : ∀ x, β x ≤ 1)
    (inside : closure (e '' support β) ⊆ range e) (K : Set M) (hK : IsCompact K)
    (r : ℝ) (hr : 0 < r) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      ∀ x, β x = 1 → ∀ v : TangentSpace I x, |mvfderiv I ψ x v| ≤
        ((12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound) / r) *
          Real.sqrt (g.inner x v v) := by
  obtain ⟨G, complete, plateau, _⟩ :=
    closedAtlas_exists_complete_metric_on_cutoff_plateau e he g contract β sβ upper inside
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let d (x : M) := Metric.infEDist x K
  have patch (x : M) : ∃ U : Opens M, x ∈ U ∧ ∀ a b : U,
      d a ≤ d b + riemannianEDistOf (G.restrictOpen U) a b := by
    refine ⟨⊤, by simp, ?_⟩
    intro a b
    exact Metric.infEDist_le_infEDist_add_edist.trans
      (add_le_add_right (riemannianEDistOf_le_restrictOpen G ⊤ a b) _)
  obtain ⟨χ, sm, unit, low, high, grad⟩ :=
    closedRegularSlice_exists_smooth_cutoff_of_local_radius_bounds G d patch r hr
  let ψ (x : M) := 1 - χ x
  refine ⟨ψ, contMDiff_const.sub sm, ?_, ?_, ?_, ?_⟩
  · have balls (z : M) (R : ℝ) : IsCompact (Metric.closedEBall z (ENNReal.ofReal R)) := by
      change IsCompact {x : M | riemannianEDistOf G x z ≤ ENNReal.ofReal R}
      simpa only [riemannianEDistOf_comm G z] using complete.closedEBall_isCompact z R
    apply compact_set_tube_has_compact_support K hK balls (mul_pos two_pos hr) ψ
    intro z hz
    simp only [ψ, high z hz, sub_self]
  · intro x
    obtain ⟨lo, hi⟩ := unit x
    exact ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩
  · intro x hx
    have eq : d x = 0 := Metric.infEDist_zero_of_mem hx
    simp only [ψ, low x (eq.trans_le bot_le), sub_zero]
  · intro x hx v
    have bound := (Riemannian.abs_inner_le_sqrt_mul_sqrt G x (gradientFun G χ x) v).trans
      (mul_le_mul_of_nonneg_right (grad x) (Real.sqrt_nonneg _))
    rw [inner_gradientFun, plateau x hx] at bound
    change |mvfderiv I ((fun _ : M => (1 : ℝ)) - χ) x v| ≤ _
    simpa only [mvfderiv_sub mdifferentiableAt_const (sm.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_sub, neg_apply, abs_neg] using bound

end RicciFlow.VolumeDichotomy
