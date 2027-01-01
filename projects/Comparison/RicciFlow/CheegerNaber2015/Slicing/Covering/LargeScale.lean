/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.FixedPrefixMass
import RicciFlow.CheegerNaber2015.Slicing.BadRadius

/-!
# The singular scale is uniformly small on the unit ball

At radii above a fixed positive threshold, every prefix has definite wedge
mass by relative volume comparison. The original higher-order variation bound
then verifies the defining inequalities on the entire interval up to one half.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- Uniform large-scale exclusion for the native scale at any fixed tolerance
η. The variation assumption is exactly the prefix estimate in (1.28) on its
original reference ball, for any common signed representatives. -/
theorem exists_uniform_singularScale_upper_bound (hn : 0 < Module.finrank ℝ E) (k : ℕ)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρh : ρ ≤ 1 / 2) (hη : 0 < η) :
    letI : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
    ∃ τ θ : ℝ, 0 < τ ∧ 0 < θ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ (u : Fin k → M → ℝ) {δ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ),
      δ ≤ τ → ∀ hδη : δ ≤ η,
      letI : MeasurableSpace M := borel M
      let U := riemannianBallOf g p (3 / 2)
      ∀ σ : Fin k → SignedMeasure M,
        (∀ j, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ) U (σ j)) →
        (∀ j, (σ j).variation U ≤ ENNReal.ofReal θ * riemannianVolumeMeasure I M g U) →
        ∀ x (hx : x ∈ riemannianBallOf g p 1), (hu.mono hδη).singularScale hg hx ≤ ρ := by
  let : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  obtain ⟨τ, c, hτ, hc, hmass⟩ :=
    exists_fixed_prefix_mass_lower_bound (I := I) hn k hρ (by linarith)
  refine ⟨τ, η * c, hτ, mul_pos hη hc, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic u δ hu hδ hδη
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro σ hσ hv x hx
  rw [(hu.mono hδη).singularScale_eq_of_reference_representatives hg hx σ hσ]
  let B := riemannianBallOf g x
  let U := riemannianBallOf g p (3 / 2)
  let μ := riemannianVolumeMeasure I M g
  let W (j : Fin k) := μ.withDensity (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u
    j.succ y))
  apply csInf_le (show BddBelow _ from ⟨0, fun _ hs => hs.1⟩)
  refine ⟨hρ.le, ?_⟩
  intro r hρr hr j
  have hsub : B r ⊆ U := (riemannianBallOf_mono g x hr.le).trans
    (riemannianBall_half_subset_three_halves g hx)
  have hw : ENNReal.ofReal c * μ U ≤ W j (B r) :=
    (hmass M g hg p hRic u hu hδ x hx j).trans (measure_mono (riemannianBallOf_mono g x hρr))
  have hfactor : ENNReal.ofReal (r ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (hρ.trans_le hρr).le zero_le_one).mpr
      (by linarith) |>.trans_eq (by norm_num))
  calc
    ENNReal.ofReal (r ^ 2) * (σ j).variation (B r) ≤ 1 * (σ j).variation U :=
      mul_le_mul' hfactor (measure_mono hsub)
    _ ≤ ENNReal.ofReal (η * c) * μ U := (one_mul _).le.trans (hv j)
    _ = ENNReal.ofReal η * (ENNReal.ofReal c * μ U) := by
      rw [ENNReal.ofReal_mul hη.le, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl hw

end DifferentialGeometry
