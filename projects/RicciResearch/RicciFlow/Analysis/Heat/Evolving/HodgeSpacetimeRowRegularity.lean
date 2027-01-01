/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSpacetimeRow

/-! Joint smoothness of the actual row in both heat times and the source
point, obtained by composing earlier adjoint and later row regularity. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc a b))
  (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc a b) r)

variable [NeZero (Module.finrank ℝ E)]

/-- On opposite sides of a fixed intermediate time, the actual two-time row
is jointly smooth in both times and the source point in every integer Sobolev
norm. The reference metric is fixed at the intermediate time. -/
theorem oneFormHeatSpacetimeRow_contMDiffOn_sobolev_split_Ioc_Ico
    {c : ℝ} (hac : a < c) (hcb : c < b) (n : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, TensorHs (g c) 0 1 (n : ℝ)) ∞
      (fun p : (ℝ × M) × ℝ => ccTensorToHs (g c) 1 (n : ℝ)
        (compactCovariantTensor (g c) (oneFormHeatSpacetimeRow g hg hflow X p)))
      ((Ioc c b ×ˢ univ) ×ˢ Ico a c) := by
  have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb.le
  have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun r hz x v w => (hflow r (hl hz) x v w).mono hl
  have hfr := fun r hz x v w => (hflow r (hr hz) x v w).mono hr
  rw [contMDiffOn_infty]
  intro k
  have hsnd : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) k
      (Prod.snd : (ℝ × M) × ℝ → ℝ) ((Ioc c b ×ˢ univ) ×ˢ Ico a c) := contMDiffOn_snd
  have hfst : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) k
      (Prod.fst : (ℝ × M) × ℝ → ℝ × M) ((Ioc c b ×ˢ univ) ×ˢ Ico a c) := contMDiffOn_fst
  have hA := (oneFormHeatAdjointEvolutionHs_contDiffOn_Icc g hac hgl hfl (g c)
    k n (n + 2 * k + 1) le_rfl).contMDiffOn.comp hsnd (fun _ hp => ⟨hp.2.1, hp.2.2.le⟩)
  have hR := ((oneFormHeatEvolutionSmoothRow_contMDiffOn_sobolev_Ioc g hgr hfr
    (n + 2 * k) X).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).comp hfst (fun _ hp => hp.1)
  apply (hA.clm_apply hR).congr
  intro p hp
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [tensorHsInclusion_ccTensorToHs]
  exact oneFormHeatSpacetimeRow_eq_adjoint_sobolev g hg hflow hac hcb n (g c) X p
    ⟨⟨hp.1.1.1, hp.1.1.2⟩, ⟨hp.2.1, hp.2.2⟩⟩

/-- Restricting to the interior preserves the previous Sobolev regularity statement. -/
theorem oneFormHeatSpacetimeRow_contMDiffOn_sobolev_split
    {c : ℝ} (hac : a < c) (hcb : c < b) (n : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, TensorHs (g c) 0 1 (n : ℝ)) ∞
      (fun p : (ℝ × M) × ℝ => ccTensorToHs (g c) 1 (n : ℝ)
        (compactCovariantTensor (g c) (oneFormHeatSpacetimeRow g hg hflow X p)))
      ((Ioo c b ×ˢ univ) ×ˢ Ioo a c) := by
  exact (oneFormHeatSpacetimeRow_contMDiffOn_sobolev_split_Ioc_Ico g hg hflow hac hcb n X).mono
    (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Ioo_subset_Ico_self)

end RicciFlow.Analysis.Heat.Evolving
