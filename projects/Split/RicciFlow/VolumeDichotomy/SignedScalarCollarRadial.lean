/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarTailBoundaryFlux
import RicciFlow.VolumeDichotomy.SignedScalarCollarBasic
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionActual

/-! # Uniform compact scalar collar cost for the actual outer tests -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On each fixed compact set the actual radial cutoff is exactly one
for all sufficiently large indices, before the temperature is chosen. -/
theorem eventually_outer_cutoff_one_on_compact
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ l : ℕ in atTop, ∀ x ∈ K, scalarTailExteriorCutoff f l x = 1 := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image f.contMDiff.continuous.continuousOn
  have hlarge : ∀ᶠ l : ℕ in atTop, R ≤ (l : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)
  filter_upwards [hlarge] with l hl
  intro x hx
  have hf : 0 ≤ f x := normalizedGradientRicciSoliton_potential_nonneg hn x
  have hfx : f x ≤ ((l + 1 : ℕ) : ℝ) := by
    have hh := hR ⟨x,hx,rfl⟩
    push_cast
    linarith
  change gaussianExhaustionCutoff (f x/(l + 1 : ℕ)) = 1
  apply gaussianExhaustionCutoff.one_of_mem_closedBall
  change dist (f x/(l + 1 : ℕ)) 0 ≤ 1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hf (by positivity))]
  exact (div_le_one (by positivity : (0:ℝ) < (l + 1 : ℕ))).mpr hfx

/-- The compact switched collar density costs O(B) uniformly in temperature,
regularized weight, and all sufficiently large outer radii. -/
theorem compact_scalar_switch_collar_radial_bound
    (g : SmoothRiemannianMetric I M) (f β : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hβ : HasCompactSupport (β : M → ℝ)) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ (W : C^∞⟮I, M; ℝ⟯) (B T : ℝ), 0 ≤ B → 4 ≤ T →
        (∀ x ∈ tsupport (β : M → ℝ), |W x| ≤ B) →
        let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
          gaussianExhaustionCutoff.contDiff T (l + 1 : ℕ)
        |∫ x, β x * scalarCollarSwitchDensity g f W h T x * ψ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤ C * B := by
  obtain ⟨C,hC,hbound⟩ := compact_scalar_switch_collar_bound g f β hn hdim hβ h hh
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_outer_cutoff_one_on_compact g f hn hβ] with l hl
  intro W B T hB hT hW ψ
  have he : (fun x => β x * scalarCollarSwitchDensity g f W h T x * ψ x) =
      fun x => β x * scalarCollarSwitchDensity g f W h T x*
        gaussianWeight (f : M → ℝ) T x := by
    funext x
    by_cases hx : x ∈ tsupport (β : M → ℝ)
    · have hξ := hl x hx
      change gaussianExhaustionCutoff (f x/(l + 1 : ℕ)) = 1 at hξ
      change β x * _ * (gaussianExhaustionCutoff (f x/(l + 1 : ℕ)) * _) = _
      rw [hξ,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul,zero_mul]
  rw [he]
  exact hbound W B T hB hT hW

end RicciFlow.VolumeDichotomy
