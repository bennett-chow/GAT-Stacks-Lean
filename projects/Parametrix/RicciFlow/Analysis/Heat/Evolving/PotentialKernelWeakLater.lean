/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreAdjoint
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelWeakLater

/-!
# The original later-volume diagonal law

The actual reverse potential construction supplies a uniform limit in the
original later measure. Original-domain canonicity transfers the same law to
every classical core, without conditions on off-slab metric values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original local metric hypothesis constructs an actual kernel core
with its later-volume diagonal law, uniformly over the earlier spatial pole. -/
theorem exists_classicalPotentialKernelCore_with_uniform_weak_later
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ K : KernelFunction M, IsClassicalPotentialKernelCore g Q a z K ∧
      ∀ s ∈ Ico a z, ∀ φ : M → ℝ, Continuous φ →
        TendstoUniformly (fun t y => ∫ x, K x t y s * φ x ∂sliceVolume g t)
          φ (𝓝[Ioc s z] s) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG Qext
    hQext.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G Qext N a z
  have hc : IsClassicalPotentialKernelCore g Q a z K :=
    (d.kernelFunction_potential_core basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_coefficients
        (fun t ht => (he t ht).symm) (fun t ht => (heQ ht).symm)
  let GR := fun r => G (-r)
  let QR := fun r x => Qext (-r) x - (1 / 2) * traceTimeDerivMetric I G (-r) x
  have hGR := contMDiffOn_reverse_metric G hG
  have hQR := contMDiffOn_reverse_potential_adjoint (g a) G isOpen_Ioo hG Qext hQext.contMDiffOn
  have hcollarR : Icc (-(z + ε / 2)) (-(a - ε / 2)) ⊆
      Neg.neg ⁻¹' Ioo (a - ε) (z + ε) := by
    intro r hr
    exact hcollar ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨dR⟩ := exists_normalParametrixAtlas basis GR
    (isOpen_Ioo.preimage continuous_neg) hGR QR hQR hcollarR
  have hflip : Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2) =
      Ioo (-(z + ε / 2)) (-(a - ε / 2)) := by
    ext r
    change (a - ε / 2 < -r ∧ -r < z + ε / 2) ↔ (-(z + ε / 2) < r ∧ r < -(a - ε / 2))
    constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
  have dR' : NormalParametrixAtlas basis GR QR
      (Neg.neg ⁻¹' Ioo (a - ε) (z + ε)) (Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2)) := by
    rw [hflip]
    exact dR
  refine ⟨K, hc, ?_⟩
  intro s hs φ hφ
  have hn := d.correctedKernel_potential_uniform_weak_later basis (g a) G isOpen_Ioo isOpen_Ioo hG
    Qext hQext.contMDiffOn dR' hN hKJ (Ioo_subset_Icc_self.trans hcollar) hs φ hφ
  have hefun : (fun t y => ∫ x, K x t y s * φ x ∂sliceVolume g t) =ᶠ[𝓝[Ioc s z] s]
      (fun t y => ∫ x, d.correctedKernel basis (g a) G Qext N a z s (t, y, x) * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (G t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    funext y
    dsimp only [K, NormalParametrixAtlas.kernelFunction, sliceVolume]
    rw [he t ⟨hs.1.trans ht.1.le, ht.2⟩]
  exact (tendstoUniformly_congr hefun).mpr hn

/-- Every original classical core has the later-volume diagonal limit,
uniformly in the earlier pole, under the exact original local metric hypothesis. -/
theorem IsClassicalPotentialKernelCore.uniform_weak_later_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    {s : ℝ} (hs : s ∈ Ico a z) (φ : M → ℝ) (hφ : Continuous φ) :
    TendstoUniformly (fun t y => ∫ x, K x t y s * φ x ∂sliceVolume g t)
      φ (𝓝[Ioc s z] s) := by
  obtain ⟨K₀, hK₀, hlim⟩ := exists_classicalPotentialKernelCore_with_uniform_weak_later g
    (hs.1.trans hs.2.le) hg Q hQ
  have hefun : (fun t y => ∫ x, K x t y s * φ x ∂sliceVolume g t) =ᶠ[𝓝[Ioc s z] s]
      (fun t y => ∫ x, K₀ x t y s * φ x ∂sliceVolume g t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    funext y
    apply integral_congr_ae
    filter_upwards with x
    have he := hK₀.unique hK
      (show ((t, x), (s, y)) ∈ kernelDomain M a z from ⟨hs.1, ht.1, ht.2⟩)
    change K x t y s = K₀ x t y s at he
    rw [he]
  exact (tendstoUniformly_congr hefun).mpr (hlim s hs φ hφ)

/-- Precisely the original weakLater field: the actual later Riemannian
volume and the original one-sided initial filter, with every continuous test. -/
theorem IsClassicalPotentialKernelCore.weakLater_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (hg : MetricFamilyLocallySmoothOn g a z)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    {s : ℝ} (hs : s ∈ Ico a z) (y : M) (φ : M → ℝ) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ x, K x t y s * φ x ∂sliceVolume g t)
      (𝓝[Ioc s z] s) (𝓝 (φ y)) :=
  (hK.uniform_weak_later_innerProduct hg hQ hs φ hφ).tendsto_at y

end RicciFlow.Analysis.Heat.Evolving
