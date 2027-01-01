/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvaluationSpacetimeRegularity
import RicciFlow.Analysis.Heat.Evolving.HodgeRowSobolevRegularity

/-! The actual smooth kernel row with varying terminal time. Factoring
through a fixed earlier adjoint lifts joint spacetime regularity to every
initial Sobolev scale. -/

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

variable (g : ℝ → SmoothRiemannianMetric I M) {s b : ℝ} (hsb : s < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s b))
  (hflow : ∀ r ∈ Icc s b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s b) r)

/-- The actual smooth unweighted row on each initial-to-current subslab.
Its values outside positive times of the slab are set to the zero field. -/
def oneFormHeatEvolutionSmoothRow
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (z : ℝ × M) :
    Tensor0SField (I := I) (M := M) ∞ 1 :=
  if hz : z.1 ∈ Ioc s b then
    oneFormHeatSmoothRow g hz.1
      (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hz.2)))
      (fun r hr x v w => (hflow r ⟨hr.1, hr.2.trans hz.2⟩ x v w).mono
        (Icc_subset_Icc le_rfl hz.2)) z.2 (X z.2)
  else 0

/-- The actual time-varying row factors through one fixed earlier adjoint
and the later spacetime evaluation. Every restricted-flow hypothesis is
derived from the original slab. -/
theorem oneFormHeatEvolutionSmoothRow_toL2_eq_adjoint_evaluation
    {c : ℝ} (hsc : s < c) (hcb : c < b)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (z : ℝ × M) (hz : z.1 ∈ Ioc c b) :
    let hl : Icc s c ⊆ Icc s b := Icc_subset_Icc le_rfl hcb.le
    let hr : Icc c b ⊆ Icc s b := Icc_subset_Icc hsc.le le_rfl
    let hgl := hg.mono (prod_mono Subset.rfl hl)
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
    let hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
    SmoothCcTensor.toL2 (compactCovariantTensor (g s)
      (oneFormHeatEvolutionSmoothRow g hg hflow X z)) =
        (oneFormHeatL2 g hsc hgl hfl).adjoint
          ((InnerProductSpace.toDual ℝ (TensorL2 0 1 (g c))).symm
            (oneFormHeatEvolutionEvaluationL2 g hgr hfr X z)) := by
  have hsz : z.1 ∈ Ioc s b := ⟨hsc.trans hz.1, hz.2⟩
  have hsub : Icc s z.1 ⊆ Icc s b := Icc_subset_Icc le_rfl hz.2
  have h := oneFormHeatSmoothRow_toL2_eq_adjoint_evaluation g hsz.1
    (hg.mono (prod_mono Subset.rfl hsub))
    (fun a ha x v w => (hflow a (hsub ha) x v w).mono hsub)
    hsc hz.1 z.2 (X z.2)
  simpa only [oneFormHeatEvolutionSmoothRow, dite_eq_left hsz,
    oneFormHeatEvolutionEvaluationL2, dite_eq_left hz] using h

variable [NeZero (Module.finrank ℝ E)]

/-- The actual smooth row is jointly smooth in terminal time and source
point through the terminal endpoint in every positive integer initial Sobolev topology. -/
theorem oneFormHeatEvolutionSmoothRow_contMDiffOn_sobolev_Ioc (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, TensorHs (g s) 0 1 ((k + 1 : ℕ) : ℝ)) ∞
      (fun z => ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor (g s) (oneFormHeatEvolutionSmoothRow g hg hflow X z)))
      (Ioc s b ×ˢ univ) := by
  intro z hz
  let c := (s + z.1) / 2
  have hsc : s < c := by dsimp only [c]; linarith [hz.1.1]
  have hcz : c < z.1 := by dsimp only [c]; linarith [hz.1.1]
  have hcb : c < b := hcz.trans_le hz.1.2
  have hl : Icc s c ⊆ Icc s b := Icc_subset_Icc le_rfl hcb.le
  have hr : Icc c b ⊆ Icc s b := Icc_subset_Icc hsc.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun a ha x v w => (hflow a (hl ha) x v w).mono hl
  have hfr := fun a ha x v w => (hflow a (hr ha) x v w).mono hr
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_adjoint_sobolev_lift g hsc hgl hfl k
  let R := (InnerProductSpace.toDual ℝ (TensorL2 0 1 (g c))).symm.toContinuousLinearEquiv
  have hmodel := A.contDiff.contMDiff.comp_contMDiffOn
    (R.contDiff.contMDiff.comp_contMDiffOn
      (oneFormHeatEvolutionEvaluationL2_contMDiffOn_Ioc g hcb hgr hfr X))
  have he (p : ℝ × M) (hp : p ∈ Ioc c b ×ˢ (univ : Set M)) :
      ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor (g s) (oneFormHeatEvolutionSmoothRow g hg hflow X p)) =
          A (R (oneFormHeatEvolutionEvaluationL2 g hgr hfr X p)) := by
    apply tensorHsToL2_injective (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    rw [tensorHsToL2_ccTensorToHs]
    have hAp := congrArg (fun B : TensorL2 0 1 (g c) →L[ℝ] TensorL2 0 1 (g s) =>
      B (R (oneFormHeatEvolutionEvaluationL2 g hgr hfr X p))) hA
    exact (oneFormHeatEvolutionSmoothRow_toL2_eq_adjoint_evaluation g hg hflow
      hsc hcb X p ⟨hp.1.1, hp.1.2⟩).trans hAp.symm
  have hzU : z ∈ Ioc c b ×ˢ (univ : Set M) := ⟨⟨hcz, hz.1.2⟩, mem_univ _⟩
  have hnear : (Ioc c b ×ˢ (univ : Set M)) ∈ 𝓝[Ioc s b ×ˢ (univ : Set M)] z := by
    have hlo : ∀ᶠ p : ℝ × M in 𝓝 z, c < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hcz
    filter_upwards [(self_mem_nhdsWithin :
      (Ioc s b ×ˢ (univ : Set M)) ∈ 𝓝[Ioc s b ×ˢ (univ : Set M)] z),
      nhdsWithin_le_nhds hlo] with p hp hc'
    exact ⟨⟨hc', hp.1.2⟩, hp.2⟩
  refine ((hmodel z hzU).mono_of_mem_nhdsWithin hnear).congr_of_eventuallyEq ?_ (he z hzU)
  filter_upwards [hnear] with p hp
  exact he p hp

/-- The actual smooth row is jointly smooth in terminal time and source
point in every positive integer initial Sobolev topology. -/
theorem oneFormHeatEvolutionSmoothRow_contMDiffOn_sobolev (k : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, TensorHs (g s) 0 1 ((k + 1 : ℕ) : ℝ)) ∞
      (fun z => ccTensorToHs (g s) 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor (g s) (oneFormHeatEvolutionSmoothRow g hg hflow X z)))
      (Ioo s b ×ˢ univ) :=
  (oneFormHeatEvolutionSmoothRow_contMDiffOn_sobolev_Ioc g hg hflow k X).mono
    (prod_mono Ioo_subset_Ioc_self Subset.rfl)

end RicciFlow.Analysis.Heat.Evolving
