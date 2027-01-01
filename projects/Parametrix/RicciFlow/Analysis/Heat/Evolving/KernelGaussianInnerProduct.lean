/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasKernelGaussian
import RicciFlow.Analysis.Heat.Evolving.KernelMetricCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Full-slab Gaussian bounds from the original local metric hypothesis -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Metric.Family
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M]

/-- One full kernel has its Gaussian upper bound and leading Gaussian
uniformly over all admissible closed-slab endpoint pairs. Only the original
local metric hypothesis is supplied; extension, atlas and order are constructed. -/
theorem IsEvolvingHeatKernel.gaussian_bound_and_uniform_limit_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    (∃ C > 0, ∃ c > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      0 < K x t y s ∧ K x t y s ≤ C * riemannianGaussian (g t) c (t - s) x y) ∧
    ∀ R > 0, ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ Icc a b, a ≤ T - τ →
      ∀ p : M, ∀ v : TangentSpace I p, (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          K p T (expMap (g T) p (Real.sqrt τ • v)) (T - τ)| < ε := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.congr_metric (fun t ht => he t ht)
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hJJ₀ := Ioo_subset_Icc_self.trans hcollar
  constructor
  · obtain ⟨C, hC, D, _hD, c, hc, hb⟩ := hKG.normalParametrix_gaussian_bounds
      (stdOrthonormalBasis ℝ E) isOpen_Ioo isOpen_Ioo hG d hN hKJ hJJ₀ hab
    refine ⟨C, hC, c, hc, fun s t has hst htb x y => ?_⟩
    have h := hb s t has hst htb x y
    exact ⟨h.1, by simpa only [he t ⟨has.trans hst.le, htb⟩] using h.2.1⟩
  · intro R hR ε hε
    filter_upwards [hKG.normalized_gaussian_uniform_of_normalAtlas
      (stdOrthonormalBasis ℝ E) isOpen_Ioo isOpen_Ioo hG d hN hKJ hJJ₀ hab hR ε hε]
      with τ hτ T hT ha p v hv
    have heT := he T hT
    have hvG : (G T).inner p v v ≤ R ^ 2 := by simpa only [heT] using hv
    simpa only [heT] using hτ T hT ha p v hvG

end RicciFlow.Analysis.Heat.Evolving
