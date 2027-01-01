/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.ManifoldFisherForm
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # Smoothness of Fisher pairings for positive density families -/

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open scoped ContDiff Manifold Topology

namespace MeasureTheory

variable {E F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]

/-- Every pairing of the actual Fisher form is smooth on the open parameter
domain of a smooth positive density. Normalization is unnecessary. -/
theorem contDiffOn_fisher_pairing (μ : Measure N) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) (k : E × N → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ))
    (hpos : ∀ x ∈ U, ∀ y, 0 < k (x, y)) (v w : E) :
    ContDiffOn ℝ ∞ (fun x => ∫ y,
      fderiv ℝ (fun z => Real.log (k (z, y))) x v *
        fderiv ℝ (fun z => Real.log (k (z, y))) x w
      ∂μ.withDensity (fun y => ENNReal.ofReal (k (x, y)))) U := by
  have hl : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) ∞
      (fun p => Real.log (k p)) (U ×ˢ univ) := by
    intro p hp
    exact (Real.contDiffAt_log.mpr (hpos p.1 hp.1 p.2).ne').comp_contMDiffWithinAt (hk p hp)
  have hd : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun p : E × N => fderiv ℝ (fun z => Real.log (k (z, p.2))) p.1)
      (U ×ˢ univ) := by
    intro p hp
    exact ((hl.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  have hi := (hk.mul ((hd.clm_apply contMDiffOn_const).mul
    (hd.clm_apply contMDiffOn_const))).integral_smul_continuous hU μ
      (fun p : E × N => k p *
        (fderiv ℝ (fun z => Real.log (k (z, p.2))) p.1 v *
          fderiv ℝ (fun z => Real.log (k (z, p.2))) p.1 w))
      (fun _ => (1 : ℝ)) continuous_const
  apply hi.contDiffOn.congr
  intro x hx
  have hc : Continuous (fun y => k (x, y)) := by
    have hs := hk.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := univ) (fun _ _ => ⟨hx, mem_univ _⟩)
    exact (contMDiffOn_univ.mp hs).continuous
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hpos x hx y).le, smul_eq_mul, one_mul]

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In a preferred source chart, the actual manifold Fisher form has smooth
coefficients in the corresponding coordinate tangent fields. -/
theorem contDiffOn_manifoldDensityFisher_chart (μ : Measure N) [IsFiniteMeasure μ]
    (ρ : M → N → ℝ)
    (hρ : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ρ))
    (hpos : ∀ x y, 0 < ρ x y) (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun z =>
      manifoldDensityFisherForm μ ρ (hρ.of_le (by simp)) hpos
        ((extChartAt I p).symm z)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))
        (TensorLieDeriv.tangentConstInChart p w ((extChartAt I p).symm z)))
      (extChartAt I p).target := by
  let k : E × N → ℝ := fun z => ρ ((extChartAt I p).symm z.1) z.2
  have hk : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, ℝ) ∞ k
      ((extChartAt I p).target ×ˢ univ) :=
    hρ.comp_contMDiffOn (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  have h := contDiffOn_fisher_pairing μ (isOpen_extChartAt_target p) k hk
    (fun _ _ _ => hpos _ _) v w
  apply h.congr
  intro z hz
  rw [manifoldDensityFisherForm_apply]
  apply integral_congr_ae
  filter_upwards with y
  have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (ρ x y)) := by
    intro x
    exact (Real.contDiffAt_log.mpr (hpos x y).ne').comp_contMDiffAt
      (f := fun q => ρ q y) (x := x)
      ((hρ.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
  have hp : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target hz
  have he (u : E) : manifoldDensityScore I ρ ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p u ((extChartAt I p).symm z)) y =
      fderiv ℝ (fun q => Real.log (k (q, y))) z u := by
    have hh := mvfderiv_tangentConstInChart_eq_fderiv hp
      (hlog.mdifferentiableAt (by simp)) u
    rw [(extChartAt I p).right_inv hz] at hh
    have hrep : writtenInExtChartAt I 𝓘(ℝ, ℝ) p (fun x => Real.log (ρ x y)) =
        (fun q => Real.log (k (q, y))) := by
      funext q
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
      rfl
    rw [hrep] at hh
    exact hh
  rw [he v, he w]

end MeasureTheory
