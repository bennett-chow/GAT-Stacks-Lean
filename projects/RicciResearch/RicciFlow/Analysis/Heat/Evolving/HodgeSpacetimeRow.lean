/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvolutionRowSobolevRegularity
import RicciFlow.Analysis.Heat.Evolving.HodgeAdjointEvolutionOperator
import RicciFlow.Analysis.Heat.Evolving.HodgeRowAdjointPropagation

/-! The actual smooth row with both heat times variable. Its local
factorization uses a fixed intermediate time and the actual adjoint evolution. -/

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

/-- The actual smooth kernel row on each positive-gap subinterval of the
original slab. The raw family is zero outside the closed positive-gap triangle. -/
def oneFormHeatSpacetimeRow
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (p : (ℝ × M) × ℝ) : Tensor0SField (I := I) (M := M) ∞ 1 :=
  if hp : a ≤ p.2 ∧ p.2 < p.1.1 ∧ p.1.1 ≤ b then
    oneFormHeatSmoothRow g hp.2.1
      (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc hp.1 hp.2.2)))
      (fun r hr x v w => (hflow r ⟨hp.1.trans hr.1, hr.2.trans hp.2.2⟩ x v w).mono
        (Icc_subset_Icc hp.1 hp.2.2)) p.1.2 (X p.1.2)
  else 0

variable [NeZero (Module.finrank ℝ E)]

/-- A fixed intermediate time gives an actual Sobolev factorization of the
row when both endpoint times vary on opposite sides of that time. -/
theorem oneFormHeatSpacetimeRow_eq_adjoint_sobolev
    {c : ℝ} (hac : a < c) (hcb : c < b) (n : ℕ) (q : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (p : (ℝ × M) × ℝ) (hp : p.1.1 ∈ Ioc c b ∧ p.2 ∈ Ico a c) :
    let hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb.le
    let hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac.le le_rfl
    let hgl := hg.mono (prod_mono Subset.rfl hl)
    let hgr := hg.mono (prod_mono Subset.rfl hr)
    let hfl := fun r hr x v w => (hflow r (hl hr) x v w).mono hl
    let hfr := fun r hz x v w => (hflow r (hr hz) x v w).mono hr
    ccTensorToHs q 1 (n : ℝ) (compactCovariantTensor q
      (oneFormHeatSpacetimeRow g hg hflow X p)) =
      oneFormHeatAdjointEvolutionHs g hac hgl hfl n q p.2
        (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) (compactCovariantTensor q
          (oneFormHeatEvolutionSmoothRow g hgr hfr X p.1))) := by
  dsimp only
  have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb.le
  have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac.le le_rfl
  have hgl := hg.mono (prod_mono Subset.rfl hl)
  have hgr := hg.mono (prod_mono Subset.rfl hr)
  have hfl := fun r hr x v w => (hflow r (hl hr) x v w).mono hl
  have hfr := fun r hz x v w => (hflow r (hr hz) x v w).mono hr
  let η := oneFormHeatEvolutionSmoothRow g hgr hfr X p.1
  obtain ⟨β, hterm, hβ⟩ := exists_oneForm_adjoint_heat_solution g hac hgl hfl η
  have htri : a ≤ p.2 ∧ p.2 < p.1.1 ∧ p.1.1 ≤ b :=
    ⟨hp.2.1, hp.2.2.trans hp.1.1, hp.1.2⟩
  have hsub : Icc p.2 p.1.1 ⊆ Icc a b := Icc_subset_Icc htri.1 htri.2.2
  have hgp := hg.mono (prod_mono Subset.rfl hsub)
  have hfp := fun r hz x v w => (hflow r (hsub hz) x v w).mono hsub
  have he : β p.2 = oneFormHeatSpacetimeRow g hg hflow X p := by
    rw [oneFormHeatSpacetimeRow, dite_eq_left htri]
    apply oneFormHeatSmoothRow_eq_of_adjoint_solution g htri.2.1 hgp hfp
      hp.2.2 hp.1.1 p.1.2 (X p.1.2) (hβ.restrict hp.2.1 le_rfl)
    simpa only [η, oneFormHeatEvolutionSmoothRow, dite_eq_left hp.1] using hterm
  have hE := oneFormHeatAdjointEvolutionHs_eq_of_solution g hac hgl hfl n q hβ
    ⟨hp.2.1, hp.2.2.le⟩
  rw [hterm, he] at hE
  exact hE.symm

end RicciFlow.Analysis.Heat.Evolving
