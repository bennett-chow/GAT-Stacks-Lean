/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierInteriorEquality
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierTestOrder

/-! # The separate forward-solver input for conjugate minimality -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The forward solver is a separate analytic input. It asks only for actual
bounded caloric solutions of smooth compact data, not any kernel comparison. -/
def HasBoundedForwardCompactSolutions
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (l h : ℝ) : Prop :=
  ∀ a ∈ Ioo l h, ∀ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ →
    HasCompactSupport φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) →
    ∃ U : ℝ → M → ℝ,
      ContinuousOn (Function.uncurry U) (Icc a h ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (Function.uncurry U) (Ioo a h ×ˢ (univ : Set M)) ∧
      U a = φ ∧ (∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
        (laplacian (LeviCivita (G t)) (G t) (U t) x) t

/-- Proper caloric barriers turn the separate forward-solver existence into
minimality of any represented subprobability fundamental solution. Competitors
are all positive fundamental solutions, with no total-mass restriction. -/
theorem IsConjugateFundamentalDensity.minimal_of_bounded_forward_compact_solutions
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q l h : ℝ} (hQ : 0 < Q) (hh : h < Q)
    {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h,
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1)
    (hsolve : HasBoundedForwardCompactSolutions (localSignScaledMetric hn Q hQ) l h) :
    IsMinimalConjugateDensity (localSignScaledMetric hn Q hQ) l h p ν k := by
  refine ⟨H,hrep,?_⟩
  intro k' H' a ha x
  let G := localSignScaledMetric hn Q hQ
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G a)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  suffices hle : k a x-k' a x ≤ 0 by linarith
  refine (continuous_le_of_smooth_compact_tests (E := E) μ
    ((H.continuous_slice ha).sub (H'.continuous_slice ha)) ?_) x
  · intro ζ hζ hζc hunit
    obtain ⟨U,hUc,hUs,hUa,hUb,hUh⟩ := hsolve a ha ζ hζ hζc hunit
    have heq := H.bounded_forward_pairing_eq_of_interior_smooth
      hn hdim hQ hh zero_le_one hrep hm ha.1 ha.2 U hUc hUs hUb hUh
    let ν' := fun t => (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
      (fun y => ENNReal.ofReal (k' t y))
    have hrep' : ∀ t ∈ Ioo l h,
        (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
          (fun y => ENNReal.ofReal (k' t y)) = ν' t := fun _ _ => rfl
    have hlow := H'.bounded_forward_duality_of_interior_smooth hn hdim hQ hh zero_le_one
      hrep' ha.1 ha.2 U hUc hUs hUb hUh
    have hi' := H'.integrable_compact_test hrep' ha hζ.continuous hζc
    rw [hUa,← ofReal_integral_eq_lintegral_ofReal hi'
      (ae_of_all _ fun y => (hunit y).1)] at hlow
    have hlowR : U h p ≤ ∫ y, ζ y ∂ν' a :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => (hunit y).1)).mp hlow
    rw [hUa,H.integral_eq_density hrep ha ζ] at heq
    rw [H'.integral_eq_density hrep' ha ζ] at hlowR
    have hi0 : Integrable (fun y => ζ y*k a y) μ :=
      (hζ.continuous.mul (H.continuous_slice ha)).integrable_of_hasCompactSupport hζc.mul_right
    have hi1 : Integrable (fun y => ζ y*k' a y) μ :=
      (hζ.continuous.mul (H'.continuous_slice ha)).integrable_of_hasCompactSupport hζc.mul_right
    have hid : (∫ y, ζ y*(k a y-k' a y) ∂μ) =
        (∫ y, ζ y*k a y ∂μ)-(∫ y, ζ y*k' a y ∂μ) := by
      simp_rw [mul_sub]
      exact integral_sub hi0 hi1
    change (∫ y, ζ y*(k a y-k' a y) ∂μ) ≤ 0
    rw [hid]
    change (∫ y, ζ y*k a y ∂μ) = U h p at heq
    change U h p ≤ ∫ y, ζ y*k' a y ∂μ at hlowR
    linarith

end RicciFlow.VolumeDichotomy
