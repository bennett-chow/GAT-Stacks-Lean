/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalProbability
import RicciFlow.Analysis.Heat.SmoothKernelEvolvingFlow
import RicciFlow.Analysis.Parabolic.CompactComparison

/-! # Central kernel mass from a concrete cutoff barrier

Fix the outer geometric patch and a cutoff whose actual Laplacians have a
uniform lower bound minus C. Only afterwards choose the pole time h small
enough that C*h≤1/2. Compact heat comparison gives mass at least one half in
the cutoff support, without assuming any Dirichlet-kernel convergence.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The cutoff heat evolution stays above its actual affine subsolution.
All analytic premises concern the original kernel and cutoff Laplacian. -/
theorem kernelEvolution_lower_of_laplacian_lower
    (g : ℝ → SmoothRiemannianMetric I M) {T C : ℝ} (hT : 0 < T)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g 0 T K)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hLap : ∀ t ∈ Ioo 0 T, ∀ x, -C ≤ sliceLaplacian g t χ x) :
    ∀ t ∈ Icc 0 T, ∀ x, χ x - C * t ≤ kernelEvolution g K 0 χ t x := by
  let u := kernelEvolution g K 0 χ
  have hu := hK.solvesContinuousData 0 ⟨le_rfl, hT⟩ χ hχ.continuous
  have hsm := hK.smoothInitial 0 ⟨le_rfl, hT⟩ χ hχ
  have hsp (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    have hi : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => (t, x)) :=
      contMDiff_const.prodMk contMDiff_id
    have hc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u t) univ :=
      hsm.comp hi.contMDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
    exact contMDiffOn_univ.mp hc
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let w : ℝ → M → ℝ := fun t x => C * t + (u t x - χ x)
  have hwt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : M) :
      HasDerivAt (fun r => w r x) (C + sliceLaplacian g t (u t) x) t := by
    convert ((hasDerivAt_id t).const_mul C).add
      ((hu.equation t ht x).sub (hasDerivAt_const t (χ x))) using 1
    all_goals simp only [w, u, id_eq, mul_one, sub_zero]
    funext r
    rfl
  have hw : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w t x := by
    apply compact_potential_supersolution_nonneg G 0 T 0 (fun _ _ => 0) w
    · exact (continuous_const.mul continuous_fst).continuousOn.add
        (hu.continuous.sub (hχ.continuous.comp continuous_snd).continuousOn)
    · intro t ht
      exact (contMDiff_const.add ((hsp t ⟨ht.1.le, ht.2.le⟩).sub hχ)).of_le (by decide)
    · intro t ht x
      exact (hwt t ht x).differentiableAt
    · simp
    · intro t ht x
      have hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u t y - χ y) :=
        (hsp t ⟨ht.1.le, ht.2.le⟩).sub hχ
      have hlap : laplacianAt G t (w t) x =
          sliceLaplacian g t (u t) x - sliceLaplacian g t χ x := by
        change laplacian (LeviCivita (g t)) (g t)
          (fun y => C * t + (u t y - χ y)) x = _
        rw [laplacian_add_const _ _ _
          (Eventually.of_forall (fun y => hd.mdifferentiable (by decide) y))
          (gradientFun_mdiffAt _ hd x),
          laplacian_sub_at_of_contMDiffAt _ _
            (hsp t ⟨ht.1.le, ht.2.le⟩ x) (hχ x)]
        rfl
      rw [(hwt t ht x).deriv, hlap]
      have hb := hLap t ht x
      simpa only [zero_mul, add_zero] using (by linarith :
        0 ≤ (C + sliceLaplacian g t (u t) x) -
          (sliceLaplacian g t (u t) x - sliceLaplacian g t χ x))
    · intro x
      change 0 ≤ C * 0 + (u 0 x - χ x)
      rw [show u 0 x = χ x from hu.initial x]
      simp
  intro t ht x
  have := hw t ht x
  change χ x - C * t ≤ u t x
  linarith

end RicciFlow.VolumeDichotomy
