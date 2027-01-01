/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryBoundary
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Analysis.Heat.Evolving.NormalClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Analysis.Heat.Evolving.NormalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalPotential
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-!
# The original normalized diagonal and potential boundary laws

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
namespace RicciFlow.VolumeDichotomy
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- A genuine classical core with the moving-pole normalized boundary, built from
its actual parametrix and correction on the same original closed source. -/
theorem exists_classicalHeatKernelCore_with_regularTrajectory_boundary
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ K : KernelFunction M, IsClassicalHeatKernelCore g a z K ∧
      ∀ T ∈ Ioc a z, ∀ p : M, ∀ γ : ℝ → M, Continuous γ →
        MDifferentiableAt 𝓘(ℝ) I γ T → γ T = p →
        Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          K p T (γ s) s) (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G (fun _ _ => 0) N a z
  have hc : IsClassicalHeatKernelCore g a z K :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  refine ⟨K, hc, ?_⟩
  intro T hT p γ hcγ hdγ hγT
  exact regularTrajectory_correctedKernel_normalized_boundary basis (g a) G isOpen_Ioo
    isOpen_Ioo hG (fun _ _ => 0) contMDiffOn_const d (by linarith) hKJ
    (Ioo_subset_Icc_self.trans hcollar) hT p γ hcγ hdγ hγT

/-- Every actual full kernel inherits the moving-pole boundary by uniqueness
on its original physical kernel domain. No boundary envelope is an input. -/
theorem regularTrajectory_kernel_normalized_boundary
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (p : M) (γ : ℝ → M) (hcγ : Continuous γ)
    (hdγ : MDifferentiableAt 𝓘(ℝ) I γ T) (hγT : γ T = p) :
    Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      K p T (γ s) s) (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  obtain ⟨L, hL, hn⟩ := exists_classicalHeatKernelCore_with_regularTrajectory_boundary g
    (hT.1.le.trans hT.2) hg
  apply (hn T hT p γ hcγ hdγ hγT).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  congr 1
  exact (hL.unique hK.classicalCore (x := ((T, p), (s, γ s))) ⟨hs.1, hs.2, hT.2⟩).symm

/-- The original normalized logarithmic potential vanishes along a moving pole
curve, as a consequence of the actual constructed-kernel boundary. -/
theorem regularTrajectory_kernelPotential_boundary
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (p : M) (γ : ℝ → M) (hcγ : Continuous γ)
    (hdγ : MDifferentiableAt 𝓘(ℝ) I γ T) (hγT : γ T = p) :
    Tendsto (fun s => kernelPotential g K s T p (γ s)) (𝓝[Ico a T] T) (𝓝 0) := by
  have hn := regularTrajectory_kernel_normalized_boundary hK hg hT p γ hcγ hdγ hγT
  have hh := ((Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hn).neg
  simp only [Real.log_one, neg_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  change -Real.log (K p T (γ s) s) - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * (T - s)) = _
  simp only [Function.comp_def]
  have hpos : 0 < 4 * Real.pi * (T - s) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hs.2)
  rw [Real.log_mul (Real.rpow_pos_of_pos hpos _).ne'
    (hK.positive s T hs.1 hs.2 hT.2 p (γ s)).ne', Real.log_rpow hpos]
  ring

/-- The square-root boundary required by reduced-action integration is proved
for every genuine moving pole curve, not assumed as a separate Harnack input. -/
theorem regularTrajectory_backward_sqrt_potential_boundary
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Ioc a b) (p : M) (γ : ℝ → M) (hcγ : Continuous γ)
    (hdγ : MDifferentiableAt 𝓘(ℝ) I γ 0) (hγ0 : γ 0 = p) :
    Tendsto (fun r => Real.sqrt r * kernelPotential g K (T - r) T p (γ r))
      (𝓝[>] 0) (𝓝 0) := by
  have hclock : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => T - s) T :=
    ((hasDerivAt_id T).const_sub T).differentiableAt.mdifferentiableAt
  have hγAt : MDifferentiableAt 𝓘(ℝ) I γ (T - T) := by
    simpa only [sub_self] using hdγ
  have hb := regularTrajectory_kernelPotential_boundary hK hg hT p
    (fun s => γ (T - s)) (hcγ.comp (continuous_const.sub continuous_id))
    (hγAt.comp T hclock) (by simpa only [sub_self] using hγ0)
  have hback : Tendsto (fun r : ℝ => T - r) (𝓝[Ioc 0 (T - a)] 0) (𝓝[Ico a T] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, sub_zero] using
        ((hasDerivAt_id (0 : ℝ)).const_sub T).continuousAt.tendsto.mono_left
          (show 𝓝[Ioc 0 (T - a)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hF := hb.comp hback
  simp only [Function.comp_def, sub_sub_cancel] at hF
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT.1)] at hF
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [mul_zero] using hs.mul hF

end RicciFlow.VolumeDichotomy
