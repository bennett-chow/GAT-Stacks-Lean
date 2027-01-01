/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Propagator
import RicciFlow.Analysis.Heat.Evolving.OneFormSlice

/-! Composition of the actual one-form heat propagator across an interior
time, first for smooth data and then on the geometric L² completions. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Evolving first to an interior time and then to the terminal time is
the original classical propagator. All smaller-slab hypotheses are derived
from the same metric and Ricci flow on the original closed interval. -/
theorem oneFormHeatMap_comp {r : ℝ} (hsr : s < r) (hrt : r < t) :
    let hl : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.le
    let hr : Icc r t ⊆ Icc s t := Icc_subset_Icc hsr.le le_rfl
    let hgl := hg.mono (prod_mono Subset.rfl hl)
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
    let hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
    (oneFormHeatMap g hrt hgr hfr).comp (oneFormHeatMap g hsr hgl hfl) =
      oneFormHeatMap g hst hg hflow := by
  dsimp only
  apply LinearMap.ext
  intro η
  have hp := oneFormHeatEvolution_isSolution g hst hg hflow η
  have hl := oneFormHeatEvolution_unique g hsr
    (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hrt.le)))
    (fun a ha x v w => (hflow a ⟨ha.1, ha.2.trans hrt.le⟩ x v w).mono
      (Icc_subset_Icc le_rfl hrt.le)) η (hp.restrict le_rfl hrt.le)
    (oneFormHeatEvolution_initial g hst hg hflow η)
  have hr := oneFormHeatEvolution_unique g hrt
    (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc hsr.le le_rfl)))
    (fun a ha x v w => (hflow a ⟨hsr.le.trans ha.1, ha.2⟩ x v w).mono
      (Icc_subset_Icc hsr.le le_rfl)) _ (hp.restrict hsr.le le_rfl)
    (hl ⟨hsr.le, le_rfl⟩)
  exact (hr ⟨hrt.le, le_rfl⟩).symm

/-- The composition law holds on all L² data, with the intermediate
geometric L² space at the intermediate metric. -/
theorem oneFormHeatL2_comp {r : ℝ} (hsr : s < r) (hrt : r < t) :
    let hl : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hrt.le
    let hr : Icc r t ⊆ Icc s t := Icc_subset_Icc hsr.le le_rfl
    let hgl := hg.mono (prod_mono Subset.rfl hl)
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
    let hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
    (oneFormHeatL2 g hrt hgr hfr).comp (oneFormHeatL2 g hsr hgl hfl) =
      oneFormHeatL2 g hst hg hflow := by
  dsimp only
  apply oneFormHeatL2_unique
  intro S
  rw [ContinuousLinearMap.comp_apply, oneFormHeatL2_toL2, oneFormHeatL2_toL2,
    compactTensorToCovariant_compactCovariantTensor]
  have h := congrArg
    (fun A : Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ]
      Tensor0SField (I := I) (M := M) ∞ 1 => A (compactTensorToCovariant (g s) S))
    (oneFormHeatMap_comp g hst hg hflow hsr hrt)
  exact congrArg (fun η => SmoothCcTensor.toL2 (compactCovariantTensor (g t) η)) h

end RicciFlow.Analysis.Heat.Evolving
