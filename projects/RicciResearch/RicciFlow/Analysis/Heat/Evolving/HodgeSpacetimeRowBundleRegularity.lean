/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeSpacetimeRowRegularity
import RicciFlow.Analysis.Sobolev.CovectorEvaluationRegularity
import RicciFlow.Geometry.Bundle.CovectorAlongMap

/-! The actual row is jointly smooth in both heat times and both spatial
endpoints as an intrinsic covector field over the initial endpoint. -/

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

private theorem row_pairing_smooth_split [NeZero (Module.finrank ℝ E)]
    {c : ℝ} (hac : a < c) (hcb : c < b)
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × M) × ℝ) × M =>
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2 (fun _ => Y z.2))
      (((Ioc c b ×ˢ univ) ×ˢ Ico a c) ×ˢ univ) := by
  rw [contMDiffOn_infty]
  intro n
  let k := Module.finrank ℝ E / 2 + 1 + n
  have hsnd : ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) I n
      (Prod.snd : ((ℝ × M) × ℝ) × M → M)
      (((Ioc c b ×ˢ univ) ×ˢ Ico a c) ×ˢ univ) := contMDiffOn_snd
  have hfst : ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) n
      (Prod.fst : ((ℝ × M) × ℝ) × M → (ℝ × M) × ℝ)
      (((Ioc c b ×ˢ univ) ×ˢ Ico a c) ×ˢ univ) := contMDiffOn_fst
  have he := (covectorHsEvaluation_contMDiff (g c) n Y).comp_contMDiffOn hsnd
  have hr := ((oneFormHeatSpacetimeRow_contMDiffOn_sobolev_split_Ioc_Ico g hg hflow
    hac hcb (k + 1) X).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).comp hfst (fun _ hz => hz.1)
  apply (he.clm_apply hr).congr
  intro z _
  dsimp only [Function.comp_apply]
  rw [covectorHsEvaluation_ccTensorToHs, compactCovariantTensor_apply_unit]
  rfl

/-- The actual row pairings are jointly smooth in both heat times and both
spatial endpoints for a≤s<t≤b, in every dimension. Outer endpoint derivatives
are taken within the given time triangle. -/
theorem oneFormHeatSpacetimeRow_joint_pairing_contMDiffOn_with_endpoints
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × M) × ℝ) × M =>
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2 (fun _ => Y z.2))
      {z | a ≤ z.1.2 ∧ z.1.2 < z.1.1.1 ∧ z.1.1.1 ≤ b} := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (z : ((ℝ × M) × ℝ) × M) :
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2 (fun _ => Y z.2) = 0 := by
      rw [RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
        (oneFormHeatSpacetimeRow g hg hflow X z.1 z.2)]
      rfl
    simpa only [hz] using (contMDiffOn_const
      (I := ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) (c := (0 : ℝ)))
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  intro z hz
  let c := (z.1.2 + z.1.1.1) / 2
  have hsc : z.1.2 < c := by dsimp only [c]; linarith [hz.2.1]
  have hct : c < z.1.1.1 := by dsimp only [c]; linarith [hz.2.1]
  have hac : a < c := hz.1.trans_lt hsc
  have hcb : c < b := hct.trans_le hz.2.2
  let S : Set (((ℝ × M) × ℝ) × M) :=
    {p | a ≤ p.1.2 ∧ p.1.2 < p.1.1.1 ∧ p.1.1.1 ≤ b}
  let U : Set (((ℝ × M) × ℝ) × M) :=
    ((Ioc c b ×ˢ univ) ×ˢ Ico a c) ×ˢ univ
  have hzU : z ∈ U :=
    ⟨⟨⟨⟨hct, hz.2.2⟩, mem_univ _⟩, ⟨hz.1, hsc⟩⟩, mem_univ _⟩
  have hs : Continuous (fun p : ((ℝ × M) × ℝ) × M => p.1.2) := by fun_prop
  have ht : Continuous (fun p : ((ℝ × M) × ℝ) × M => p.1.1.1) := by fun_prop
  have hnear : U ∈ 𝓝[S] z := by
    have hlo : ∀ᶠ p : ((ℝ × M) × ℝ) × M in 𝓝 z, c < p.1.1.1 :=
      (isOpen_lt continuous_const ht).mem_nhds hct
    have hhi : ∀ᶠ p : ((ℝ × M) × ℝ) × M in 𝓝 z, p.1.2 < c :=
      (isOpen_lt hs continuous_const).mem_nhds hsc
    filter_upwards [(self_mem_nhdsWithin : S ∈ 𝓝[S] z),
      nhdsWithin_le_nhds hlo, nhdsWithin_le_nhds hhi] with p hp hcp hpc
    exact ⟨⟨⟨⟨hcp, hp.2.2⟩, mem_univ _⟩, ⟨hp.1, hpc⟩⟩, mem_univ _⟩
  exact (row_pairing_smooth_split g hg hflow hac hcb X Y z hzU).mono_of_mem_nhdsWithin hnear

/-- Interior restriction of the full positive-gap row regularity theorem. -/
theorem oneFormHeatSpacetimeRow_joint_pairing_contMDiffOn
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ((ℝ × M) × ℝ) × M =>
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2 (fun _ => Y z.2))
      {z | a < z.1.2 ∧ z.1.2 < z.1.1.1 ∧ z.1.1.1 < b} := by
  exact (oneFormHeatSpacetimeRow_joint_pairing_contMDiffOn_with_endpoints g hg hflow X Y).mono
    (fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.le⟩)

/-- Intrinsic covector-bundle smoothness of the actual row in all four
spacetime variables, with no global frame and no curvature sign assumption. -/
theorem oneFormHeatSpacetimeRow_joint_bundle_contMDiffOn_with_endpoints
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : ((ℝ × M) × ℝ) × M => (⟨z.2,
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y)))
      {z | a ≤ z.1.2 ∧ z.1.2 < z.1.1.1 ∧ z.1.1.1 ≤ b} := by
  intro z hz
  apply RicciFlow.Geometry.Bundle.contMDiffWithinAt_covectorAlongMap_of_apply
    (I := I) (J := ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I)
    (Prod.snd : ((ℝ × M) × ℝ) × M → M) _ z hz contMDiffWithinAt_snd
  intro Y
  exact (oneFormHeatSpacetimeRow_joint_pairing_contMDiffOn_with_endpoints g hg hflow X Y z hz)

/-- Interior restriction of the full positive-gap covector-bundle regularity theorem. -/
theorem oneFormHeatSpacetimeRow_joint_bundle_contMDiffOn
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z : ((ℝ × M) × ℝ) × M => (⟨z.2,
        oneFormHeatSpacetimeRow g hg hflow X z.1 z.2⟩ :
          TotalSpace (Tensor0SModel 1 ℝ E) (fun y => Tensor0SSpace 1 I y)))
      {z | a < z.1.2 ∧ z.1.2 < z.1.1.1 ∧ z.1.1.1 < b} := by
  exact (oneFormHeatSpacetimeRow_joint_bundle_contMDiffOn_with_endpoints g hg hflow X).mono
    (fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.le⟩)

end RicciFlow.Analysis.Heat.Evolving
