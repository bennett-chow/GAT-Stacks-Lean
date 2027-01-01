/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.UniformLocalSignedGradient
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceAverage
import RicciFlow.Analysis.Heat.Evolving.CanonicalForwardLaws
import RicciFlow.Analysis.Heat.Evolving.WeightedDataRegularity
import RicciFlow.Analysis.Heat.Evolving.CanonicalHeatWeightLaws
import RicciFlow.Analysis.Integration.DistanceAverage
import RicciFlow.Analysis.Integration.MovingGaussianFirstMoment
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Uniform intrinsic gradient from local distance oscillation -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- A heat solution within a fixed additive distance of reference distance
has a uniform intrinsic gradient bound at the final time. The proof subtracts
one constant per center and uses signed local energy; no global value cap or
noncollapse is assumed. -/
theorem distance_controlled_heat_gradient_bound
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : RiemannianMetricComplete (I := I) (g b)) (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    {D : ℝ} (hD : 0 ≤ D)
    (hclose : ∀ t ∈ Ioc a b, ∀ x,
      |u t x - (riemannianEDistOf (g b) p x).toReal| ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      (g b).inner x (gradientFun (g b) (u b) x) (gradientFun (g b) (u b) x) ≤ C := by
  let r := Real.sqrt ((b - a) / 16)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by norm_num))
  have hr2 : 16 * r ^ 2 = b - a := by
    dsimp only [r]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (b - a) / 16)]
    ring
  have hsub : Icc (b - 8 * r ^ 2) b ⊆ Ioc a b := by
    intro t ht
    exact ⟨by nlinarith [ht.1], ht.2⟩
  have hsubo : Ioo (b - 8 * r ^ 2) b ⊆ Ioo a b := by
    intro t ht
    exact ⟨(hsub (Ioo_subset_Icc_self ht)).1, ht.2⟩
  have hsubcc : Icc (b - 8 * r ^ 2) b ⊆ Icc a b :=
    fun t ht => ⟨(hsub ht).1.le, (hsub ht).2⟩
  have hRm' : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B := by
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] using hRm
  obtain ⟨hRic, Λ, hΛ, hlower, hupper⟩ :=
    hamilton_reference_geometry g hab (by omega) hB hflow hc hRm'
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
  let θ := (Module.finrank ℝ E : ℝ) ^ 2 * B
  let A := D + 4 * r
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E by omega))) hB
  have hθ : 0 ≤ θ := mul_nonneg (sq_nonneg _) hB
  have hA : 0 < A := by dsimp only [A]; positivity
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g b).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨(g b).inner, (g b).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) (g b) := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (g b) x v
  have hdist (x y : M) : dist x y = (riemannianEDistOf (g b) x y).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) (g b) hEnorm]
    exact HopfRinow.riemMetric_dist_eq (I := I) (M := M) x y
  refine ⟨preliminaryGradientConstant (Module.finrank ℝ E) Λ κ θ 0 0 0 r * A ^ 2,
    mul_pos (preliminaryGradientConstant_pos _ hΛ le_rfl hr) (sq_pos_of_pos hA), ?_⟩
  intro o
  let v := fun t x => u t x - dist p o
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc (b - 8 * r ^ 2) b ×ˢ univ) :=
    (hu.mono (prod_mono_left hsub)).sub contMDiffOn_const
  have hs (t : ℝ) (ht : t ∈ Ioc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hveq (t : ℝ) (ht : t ∈ Ioo (b - 8 * r ^ 2) b) (x : M) :
      HasDerivAt (fun s => v s x)
        (laplacian (metricCov (g t)) (g t) (v t) x - (0 : ℝ) * v t x) t := by
    have hh := (heq t (hsubo ht) x).sub_const (dist p o)
    dsimp only [v]
    simp only [zero_mul, sub_zero]
    change HasDerivAt _ (laplacian (LeviCivita (g t)) (g t)
      (fun y => u t y - dist p o) x) t
    rw [laplacian_sub_const (LeviCivita (g t)) (g t) _
      ((hs t (hsub (Ioo_subset_Icc_self ht))).mdifferentiable (by simp))]
    exact hh
  have hbnd (t : ℝ) (ht : t ∈ Icc (b - 8 * r ^ 2) b) (x : M)
      (hx : x ∈ riemannianClosedBallOf (g b) o (4 * r)) : |v t x| ≤ A := by
    have hxR : dist o x ≤ 4 * r := by
      rw [hdist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hc' : |u t x - dist p x| ≤ D := by simpa only [hdist] using hclose t (hsub ht) x
    have hd' : |dist p x - dist p o| ≤ dist o x := by
      simpa only [dist_comm p x, dist_comm p o, dist_comm o x] using abs_dist_sub_le x o p
    have hh := abs_add_le (u t x - dist p x) (dist p x - dist p o)
    dsimp only [v, A]
    rw [sub_add_sub_cancel] at hh
    linarith
  have hgrad := uniform_local_signed_potential_gradient_bound (g b) hc hn g o hr hΛ
    hκ hθ (le_refl 0) (le_refl 0) (le_refl 0) hA hRic
    (hflow.metric_local_extension.mono hsubcc) v (fun _ _ => 0)
    (fun t x => metricRicciAt (g t) x) hv (fun _ _ => mdifferentiable_const)
    (fun t ht x V W => by
      rw [metricRicciAt_apply_eq_ricciTensor]
      exact (hflow.equation t (hsubcc (Ioo_subset_Icc_self ht)) x V W).hasDerivAt
        (Icc_mem_nhds (hsubo ht).1 (hsubo ht).2)) hveq hbnd
    (fun _ _ _ _ => by simp only [sub_self, zero_mul, le_refl])
    (fun _ _ _ => by norm_num)
    (fun t _ x => by simp only [gradientFun_const, map_zero, le_refl])
    (fun t ht => hlower t (hsubcc ht)) (fun t ht => hupper t (hsubcc ht))
    (fun t ht x => abs_volume_rate_le_of_curvature_bound g hflow hRm' (hsubo ht) x)
  have hvg : gradientFun (g b) (v b) o = gradientFun (g b) (u b) o := by
    dsimp only [v]
    rw [gradientFun_sub (g b) ((hs b ⟨hab, le_rfl⟩).mdifferentiable (by simp) o)
      mdifferentiableAt_const, gradientFun_const, sub_zero]
  rw [hvg] at hgrad
  exact hgrad

end RicciFlow.Analysis.Heat.Evolving
