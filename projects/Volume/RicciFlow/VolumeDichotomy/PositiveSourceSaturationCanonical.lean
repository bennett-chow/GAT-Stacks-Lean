/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationCutoff
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationLimit

/-! # The actual potential cutoffs give a uniform vanishing saturation error -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- One actual potential profile and one constant are chosen before the
supersolution, cutoff radius or saturation level. The compact-test error is
`8LD/(Q R)` in the actual scaled shrinker metric and contains no norm of `U`. -/
theorem exists_positiveSourceSaturation_canonical_cutoffs
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4) :
    ∃ (χ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ χ ∧ 0 < D ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z ≤ 1, χ z = 1) ∧ (∀ z ≥ 2, χ z = 0) ∧
      ∀ (Q R t : ℝ) (hQ : 0 < Q), 0 < R → t < Q →
        let G := localSignScaledMetric hn Q hQ t
        let ζ := regularitySpatialCutoff hn Q χ R
        ∀ (U : ℝ → M → ℝ) (x : M) (L qsource : ℝ), 0 < L →
          ContMDiff I 𝓘(ℝ) ∞ (U t) → DifferentiableAt ℝ (fun s => U s x) t →
          0 ≤ U t x →
          qsource ≤ deriv (fun s => U s x) t - laplacian (LeviCivita G) G (U t) x →
          (ζ t x)^2 * positiveSourceSaturationSlope L (U t x) * qsource - 8*L*D/(Q*R) ≤
            deriv (fun s => (ζ s x)^2 * positiveSourceSaturation L (U s x)) t -
              laplacian (LeviCivita G) G
                (fun y => (ζ t y)^2 * positiveSourceSaturation L (U t y)) x := by
  obtain ⟨χ,D,hχ,hD,hunit,hone,hzero,hcuts⟩ := exists_regularity_spatial_cutoff hn hdim
  refine ⟨χ,D,hχ,hD,hunit,hone,hzero,?_⟩
  intro Q R t hQ hR ht G ζ U x L qsource hL hU htU hU0 hsource
  have hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t) :=
    hχ.contMDiff.comp ((scalarCanonicalPotential_smooth hn (t/Q)).div_const R)
  have htζ := ((hχ.differentiable (by simp) _).hasDerivAt).comp t
    ((scaledPotential_forced_heat hn hdim hQ ht x).div_const R)
  have hb : |ζ t x| ≤ 1 := by
    change |χ (scalarCanonicalPotential hn (t/Q) x/R)| ≤ 1
    have h := hunit (scalarCanonicalPotential hn (t/Q) x/R)
    have hb := abs_le.mpr (show -1 ≤ χ (scalarCanonicalPotential hn (t/Q) x/R) ∧
        χ (scalarCanonicalPotential hn (t/Q) x/R) ≤ 1 from
      ⟨(by linarith [h.1]), h.2⟩)
    exact hb
  obtain ⟨hg,hr⟩ := hcuts Q R t hQ hR ht x
  have hp := positiveSourceSaturation_cutoff_supersolution_of_bounds G hL hU hζ x
    htU htζ.differentiableAt hU0 hsource hb hg hr
  convert hp using 1; ring

/-- The same actual canonical cutoffs tend pointwise to one at every
spacetime point; this is the hypothesis used in the first Fatou passage. -/
theorem positiveSourceSaturation_canonical_cutoff_tendsto_one
    (hn : normalizedGradientRicciSoliton g f) {χ : ℝ → ℝ}
    (hone : ∀ z ≤ (1 : ℝ), χ z = 1) (Q t : ℝ) (x : M) :
    Filter.Tendsto (fun n : ℕ => regularitySpatialCutoff hn Q χ ((n : ℝ)+1) t x)
      Filter.atTop (𝓝 1) :=
  positiveSourceSaturation_profile_cutoff_tendsto_one hone (scalarCanonicalPotential hn (t/Q) x)

end RicciFlow.VolumeDichotomy
