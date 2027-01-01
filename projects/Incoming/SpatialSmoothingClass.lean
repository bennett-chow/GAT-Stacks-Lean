/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds

/-! # The volume of the thickened spatial class

Use the positive open patch to bound the limiting mass from below. A
single reference multiple dominates all the positive thickenings. The
determinant convergence also holds on the exceptional set.
-/

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

namespace MMPCheck

open private thick_ratio_continuous thick_pos from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLowerMass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M]
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- All the hypotheses on the class needed by the smooth comparison
follow from semipositivity, a positive patch and Kähler thickening. -/
theorem spatial_smoothing_class (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (A : DifferentialForm II M 2)
    (hA : IsClosedReal11 A) (hsem : ∀ x, SemiposAt A x)
    (patch : ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, PosAt A x)
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {δ : ℕ → ℝ} (hδ : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0)) :
    let β := canonicalFundamentalForm g
    let θ := fun j => A + δ j • β
    let L := fun j => ∫ x, volumeRatio (θ j) β x ∂μ
    let l := ∫ x, volumeRatio A β x ∂μ
    0 < l ∧ Tendsto L atTop (𝓝 l) ∧ (∀ j, 0 < L j) ∧
    (∀ j, IsReal11 (θ j)) ∧ (∀ j x, PosAt (θ j) x) ∧
    (∀ j, DifferentialForm.exteriorDerivative (θ j) = 0) ∧
    ∃ H : ℝ, ∀ j x, SemiposAt (H • β - θ j) x := by
  intro β θ L l
  obtain ⟨hb, hp, _, upper⟩ := native_disc_class_bounds g isCompact_univ hg
  obtain ⟨H, hH, bound⟩ := upper A A hA hA
  have control (j) :
      (∀ x, SemiposAt (H • β - θ j) x) ∧ DifferentialForm.exteriorDerivative (θ j) = 0 := by
    have h := (bound 1 one_pos 0 ⟨le_rfl, zero_le_one⟩).1 (δ j) ⟨(hδ j).1.le, (hδ j).2⟩
    simpa only [zero_div, sub_zero, one_smul, zero_smul, add_zero] using h
  have realθ (j) : IsReal11 (θ j) := isReal11_add hA.2 (isReal11_smul _ hb)
  have pos (j x) : PosAt (θ j) x := thick_pos β A x (hp x) (hsem x) _ (hδ j).1
  obtain ⟨_, hl, lower⟩ := native_disc_lower_mass β isCompact_univ hb hp μ
    inferInstance inferInstance A hA.2 hsem patch
  refine ⟨hl, ?_, ?_, realθ, pos, fun j => (control j).2, H, fun j => (control j).1⟩
  · have big : IsReal11 (H • β) := isReal11_smul _ hb
    have hbig (x) : PosAt (H • β) x := posAt_smul hH (hp x)
    have hi : Integrable (volumeRatio (H • β) β) μ :=
      (thick_ratio_continuous β _ hb hp big hbig).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine tendsto_integral_of_dominated_convergence (volumeRatio (H • β) β)
      (fun j => (thick_ratio_continuous β _ hb hp (realθ j) (pos j)).aestronglyMeasurable)
      hi (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (volumeRatio_pos (realθ j) (pos j x) hb (hp x)).le]
      exact (form_trace_volume E M (θ j) (H • β) β β x (realθ j) big hb hb
        (pos j x) (hbig x) (hp x)).2.1 ((control j).1 x)
    have hc : Continuous (fun t : ℝ => volumeRatio (A + t • β) β x) := by
      simp only [volumeRatio, twistedGram_add, twistedGram_smul]
      exact ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det.div_const
        _).sqrt
    simpa only [zero_smul, add_zero, Function.comp_def] using (hc.tendsto 0).comp lim
  intro j
  refine hl.trans_le (lower _ (realθ j) (pos j) ?_)
  intro x
  dsimp only [θ]
  rw [add_sub_cancel_left]
  intro v
  by_cases hv : v = 0
  · subst v
    exact le_of_eq (((δ j • β) x).map_coord_zero 0 rfl).symm
  exact (posAt_smul (hδ j).1 (hp x) v hv).le

end MMPCheck
