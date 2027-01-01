/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialLocalPositive
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelNormalRepresentation
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelSmoothSolutions
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # Uniform quantitative local positivity of the original potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open HeatParametrix RicciFlow.Analysis.Parabolic DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual potential kernel satisfies the uniform near-diagonal lower
bound in the original arbitrary normed model. The extended-distance formulation
also applies to disconnected manifolds without treating infinity as zero. -/
theorem IsClassicalPotentialKernelCore.local_positive_edist
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ h₀ > 0, ∃ c₀ > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → t - s ≤ h₀ →
      ∀ x y : M, riemannianEDistOf (g t) x y ≤ ENNReal.ofReal (Real.sqrt (t - s)) →
        c₀ * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ K x t y s := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨η, hη, G, hG, heG⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let GJ : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (G t)
  have hGJ := modelChangeMetric_contMDiffOn e G (Ioo (a - η) (z + η)) hG
  have hQJ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Qext) :=
    (contMDiff_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQext
  let b := stdOrthonormalBasis ℝ F
  have hcollar : Icc (a - η / 2) (z + η / 2) ⊆ Ioo (a - η) (z + η) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas b GJ isOpen_Ioo hGJ Qext
    hQJ.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - η / 2) (z + η / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJJ₀ := Ioo_subset_Icc_self.trans hcollar
  let N := Module.finrank ℝ F + 4
  have hN2 : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ F)
    linarith
  have hKG : IsClassicalPotentialKernelCore (fun r => modelChangeMetric e (g r)) Q a z K :=
    hK.identity_model_pullback Φ.symm (fun _ => rfl)
  have hKGext : IsClassicalPotentialKernelCore GJ Qext a z K :=
    hKG.congr_coefficients (fun r hr => congrArg (modelChangeMetric e) (heG r hr)) heQ
  have hnormal := d.kernelFunction_potential_core b (GJ a) GJ isOpen_Ioo isOpen_Ioo
    hGJ Qext hQJ.contMDiffOn hN2 hKJ hJJ₀
  have heK := hKGext.unique hnormal
  obtain ⟨h₀, hh₀, c₀, hc₀, hb⟩ := d.potential_correctedKernel_local_positive b (GJ a) GJ
    isOpen_Ioo isOpen_Ioo hGJ Qext hQJ.contMDiffOn
    (lt_trans (by norm_num) hN2) hKJ hJJ₀
  refine ⟨h₀, hh₀, c₀, hc₀, fun s t has hst htz hgap x y hdist => ?_⟩
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  have hdG : riemannianEDistOf (GJ t) x y ≤ ENNReal.ofReal (Real.sqrt (t - s)) := by
    simpa only [GJ, modelChangeMetric_edist, heG t ht] using hdist
  have h := hb s t has hst htz hgap x y hdG
  have he : d.correctedKernel b (GJ a) GJ Qext N a z s (t, y, x) = K x t y s :=
    heK (x := ((t, x), (s, y))) ⟨has, hst, htz⟩
  rw [he] at h
  simpa only [← hdim] using h

/-- On the original connected compact slab, the actual finite later-time
Riemannian distance gives the stated c h^(-dim/2) lower bound. The constants
precede all admissible endpoint pairs and spatial poles, for general Q. -/
theorem IsClassicalPotentialKernelCore.local_positive [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ h₀ > 0, ∃ c₀ > 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → t - s ≤ h₀ →
      ∀ x y : M, (riemannianEDistOf (g t) x y).toReal ≤ Real.sqrt (t - s) →
        c₀ * (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ K x t y s := by
  obtain ⟨h₀, hh₀, c₀, hc₀, hb⟩ := hK.local_positive_edist haz hg hQ
  refine ⟨h₀, hh₀, c₀, hc₀, fun s t has hst htz hgap x y hdist => ?_⟩
  exact hb s t has hst htz hgap x y
    ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top (g t) x y)
      (Real.sqrt_nonneg _)).mpr hdist)

end RicciFlow.Analysis.Heat.Evolving
