/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicKernelGaussian
import RicciFlow.Analysis.Heat.Evolving.KernelMetricCongr
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # One retained geometric parametrix family for the full Gaussian remainder -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian HeatParametrix
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The original local metric hypothesis produces one genuine normal atlas
and one coefficient sequence for every sufficiently high truncation order.
The Gaussian remainder uses the original kernel, metric and intrinsic finite
formula on the whole closed slab. The atlas is tied to an actual smooth collar
extension agreeing with the original family at both endpoint faces. -/
theorem IsEvolvingHeatKernel.exists_normalParametrix_gaussian_remainders
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a < b) :
    ∃ ε > 0, ∃ G : ℝ → SmoothRiemannianMetric I M,
      EqOn G g (Icc a b) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo (a - ε) (b + ε) ×ˢ univ) ∧
      ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∃ d : NormalParametrixAtlas
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
          (fun t => modelChangeMetric e (G t)) (fun _ _ => 0)
          (Ioo (a - ε) (b + ε)) (Ioo (a - ε / 2) (b + ε / 2)),
        ∀ N : ℕ, (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 →
        ∃ D > 0, ∃ c > 0, ∀ s t : ℝ,
          a ≤ s → s < t → t ≤ b → ∀ x y : M,
          |K x t y s -
            intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
            D * (t - s) ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-(riemannianEDistOf (g t) x y).toReal ^ 2 / (c * (t - s))) := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let G' := fun t => modelChangeMetric e (G t)
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ F) G' isOpen_Ioo
    (modelChangeMetric_contMDiffOn e G _ hG) (fun _ _ => 0) contMDiffOn_const hcollar
  have hKG : IsEvolvingHeatKernel G a b K := hK.congr_metric (fun t ht => he t ht)
  refine ⟨ε, hε, G, he, hG, e, d, fun N hN => ?_⟩
  obtain ⟨D, hD, c, hc, hb⟩ := hKG.intrinsicNormalParametrix_gaussian_remainder e
    (stdOrthonormalBasis ℝ F) isOpen_Ioo isOpen_Ioo hG d hN hKJ
      (Ioo_subset_Icc_self.trans hcollar) hab
  refine ⟨D, hD, c, hc, fun s t has hst htb x y => ?_⟩
  simpa only [intrinsicNormalParametrix, Set.indicator, he t ⟨has.trans hst.le, htb⟩]
    using hb s t has hst htb x y

end RicciFlow.Analysis.Heat.Evolving
