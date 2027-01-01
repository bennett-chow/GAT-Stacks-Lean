/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.RicciSoliton
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized

/-! # The same canonical potential in the zero-density equality case -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Identically zero actual Perelman density on the open positive-time region
forces both the soliton equation and Hamilton normalization for its exact
logarithmic potential. No additive adjustment of the potential is made. -/
theorem soliton_and_hamiltonNormalized_of_slicePerelmanV_zero {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    (hzero : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hTτ : T - τ ∈ D.regular) :
    let f : C^∞⟮I, M; ℝ⟯ :=
      ⟨perelmanPotential (Module.finrank ℝ E) τ (u τ),
        potential_slice Dr (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u
          (Module.finrank ℝ E) hu hτ hτpos (hpos τ ⟨hτ, hτpos⟩)⟩
    gradientRicciSoliton (S.base.metric (T - τ)) f τ⁻¹ ∧
      hamiltonNormalized (S.base.metric (T - τ)) f τ⁻¹ := by
  have hHJ : ∀ r ∈ Dr.regular, 0 < r → ∀ x : M,
      2 * deriv (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) x) r +
        ((reverseFamily (flowG S) T).metric r).inner x
          (gradientFun ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x)
          (gradientFun ((reverseFamily (flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) x) -
        S.scalar (T - r) x + perelmanPotential (Module.finrank ℝ E) r (u r) x / r = 0 := by
    intro r hr hrpos x
    have hz := hzero r ⟨hr, hrpos⟩ x
    change perelmanV (reverseFamily (flowG S) T) (fun q => S.scalar (T - q)) u r x = 0 at hz
    unfold perelmanV at hz
    have hb := (mul_eq_zero.mp hz).resolve_right (hpos r ⟨hr, hrpos⟩ x).ne'
    have hpde := (potential_pde Dr (reverseFamily (flowG S) T)
      (fun q y => -S.scalar (T - q) y) u (Module.finrank ℝ E)
      hu hr hrpos (hpos r ⟨hr, hrpos⟩) x).deriv
    rw [hpde]
    dsimp only [gradientAt] at hb
    simp only [sub_neg_eq_add]
    field_simp [hrpos.ne']
    nlinarith only [hb]
  simpa only [one_div, reverseFamily, flowG] using
    gradientRicciSoliton_and_hamiltonNormalized_of_hamilton_jacobi S hS T u hu hpos
      hτ hτpos hTτ hHJ

variable [SigmaCompactSpace M]

/-- Scaling the same complete slice by exactly inverse backward time produces
a normalized complete shrinker with the unchanged canonical potential. -/
theorem normalized_shrinker_of_slicePerelmanV_zero {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    (hzero : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hTτ : T - τ ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric (T - τ))) :
    let f : C^∞⟮I, M; ℝ⟯ :=
      ⟨perelmanPotential (Module.finrank ℝ E) τ (u τ),
        potential_slice Dr (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u
          (Module.finrank ℝ E) hu hτ hτpos (hpos τ ⟨hτ, hτpos⟩)⟩
    normalizedGradientRicciSoliton
      (scaleMetric τ⁻¹ (inv_pos.mpr hτpos) (S.base.metric (T - τ))) f := by
  obtain ⟨hsol, hnorm⟩ :=
    soliton_and_hamiltonNormalized_of_slicePerelmanV_zero S hS T u hu hpos hzero hτ hτpos hTτ
  exact normalizedGradientRicciSoliton_scaleMetric_of_hamiltonNormalized
    hcomplete hsol hnorm (inv_pos.mpr hτpos)

end RicciFlow.Analysis.Entropy
