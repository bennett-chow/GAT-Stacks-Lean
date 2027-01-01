/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixLaterDelta
import RicciFlow.Analysis.Heat.Evolving.AtlasParametrixResidual
import RicciFlow.Analysis.Heat.Evolving.FiniteParametrixComparison

/-!
# The original actual finite-parametrix remainder producer

The original signed delta law is derived from retained normal geometry for
all finite orders. Together with the actual residual estimate it gives the
unchanged Revision 48 producer, with one constant for every full kernel and
a time cap covering the whole slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact signed approximate identity of every retained finite parametrix,
with the original later-volume convention and original endpoint filter. -/
theorem atlasParametrix_signedApproximateIdentity
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a b : ℝ} (hKJ : Icc a b ⊆ J) :
    SignedApproximateIdentity g (atlasParametrix basis g J₀ J d N) a b := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y t ht
    have hi := (d.later_integrable_and_tendsto basis g N (hKJ ⟨hs.1, hs.2.le⟩) y
      (fun _ => 1) continuous_const).1 t (hKJ ⟨hs.1.trans ht.1.le, ht.2⟩) ht.1
    simpa only [atlasParametrix, sliceVolume, mul_one] using hi
  · intro s hs y
    have hl := d.later_absolute_mass_tendsto basis g N (hKJ ⟨hs.1, hs.2.le⟩) y
    have hb := hl.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    refine ⟨2, by norm_num, ?_⟩
    exact (hb.mono (fun _ ht => ht.le)).filter_mono
      (nhdsWithin_mono s (fun _ ht => ht.1))
  · intro s hs y φ hφ
    exact (d.later_integrable_and_tendsto basis g N (hKJ ⟨hs.1, hs.2.le⟩) y φ hφ).2.mono_left
      (nhdsWithin_mono s (fun _ ht => ht.1))

/-- The exact original geometric producer. Residual estimates, signed delta
laws, both genuine integrability conclusions and the numerical remainder are
proved for the same retained atlas; no estimate is an atlas field. -/
theorem actual_parametrix_remainder
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (J₀ J : Set ℝ)
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (a b : ℝ) :
    actualParametrixRemainderStatement basis g J₀ J d a b := by
  intro hab hKJ hg N hN
  have hP := atlasParametrix_kernelSmoothOn basis g d N hKJ
  have hδ := atlasParametrix_signedApproximateIdentity basis g d N hKJ
  obtain ⟨A, hA, hR⟩ := atlasParametrix_residualBound basis g d N hab.le hKJ hg
  refine ⟨hP, hδ, A, hA, b - a, sub_pos.mpr hab, hR (b - a), ?_⟩
  intro K hK
  exact finite_parametrix_comparison g K (atlasParametrix basis g J₀ J d N) a b N A (b - a)
    hab hg hK hP hδ hN hA (sub_pos.mpr hab) (hR (b - a))

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
