/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # Uniform energy and amplitude for the whole finite sum of native heat seeds -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Summing before taking the directional derivative preserves uniform initial energy.
The input bound for each summand is tested on Dirac probabilities to obtain simultaneous
pointwise bounds, so the eventual estimate covers any moving terminal pole. -/
theorem closedLine_finite_seed_sum_uniform_bounds {J : Type*} [Fintype J]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : J → ℕ → M → ℝ)
    (smooth : ∀ j i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f j i))
    (cap : ∀ j, ∃ B : ℝ, ∀ i x, |f j i x| ≤ B)
    (energy : ∀ j, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ μ : Measure M, IsProbabilityMeasure μ →
      (∫ x, normGradSqFun (G i) (f j i) x ∂μ) ≤ C) :
    let F i x := ∑ j, f j i x
    ∃ B C : ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i) ∧ ∀ x, |F i x| ≤ B) ∧
      ∀ᶠ i in atTop, ∀ μ : Measure M, IsProbabilityMeasure μ →
        (∫ x, normGradSqFun (G i) (F i) x ∂μ) ≤ C := by
  classical
  intro F
  choose B hB using cap
  choose C hC using energy
  have point (j : J) : ∀ᶠ i in atTop, ∀ x, normGradSqFun (G i) (f j i) x ≤ C j := by
    filter_upwards [hC j] with i hi x
    have ms := (normGradSqFun_continuous (G i) (smooth j i)).stronglyMeasurable
    simpa only [integral_dirac' _ x ms]
      using hi (Measure.dirac x) inferInstance
  have partialBound (S : Finset J) : ∃ c : ℝ, ∀ᶠ i in atTop, ∀ x,
      normGradSqFun (G i) (fun z => ∑ j ∈ S, f j i z) x ≤ c := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0,.of_forall fun i x => ?_⟩
      simp only [Finset.sum_empty,normGradSqFun_def,
        DifferentialGeometry.Geometry.Operator.gradFun_const,map_zero,le_refl]
    | @insert j S fresh ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨2*(C j+c),?_⟩
      filter_upwards [point j,hc] with i head tail x
      let g := G i
      let b z := ∑ k ∈ S, f k i z
      have sb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ b := contMDiff_finsetSum fun k _ => smooth k i
      let v := gradientFun g (f j i) x
      let w := gradientFun g b x
      have pos := metric_inner_self_nonneg g x (v-w)
      have hv : g.inner x v v ≤ C j := head x
      have hw : g.inner x w w ≤ c := tail x
      simp only [Finset.sum_insert fresh]
      change g.inner x (gradientFun g (fun z => f j i z + b z) x)
        (gradientFun g (fun z => f j i z + b z) x) ≤ _
      rw [gradientFun_add g ((smooth j i).mdifferentiableAt (by simp))
        (sb.mdifferentiableAt (by simp))]
      change g.inner x (v+w) (v+w) ≤ _
      simp only [map_add,add_apply,map_sub,sub_apply] at pos ⊢
      linarith
  obtain ⟨c,hc⟩ := partialBound Finset.univ
  refine ⟨∑ j, B j,c,fun i => ⟨contMDiff_finsetSum (fun j _ => smooth j i),fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hB j i x)⟩,?_⟩
  filter_upwards [hc] with i hi μ hμ
  let : IsProbabilityMeasure μ := hμ
  have hnorm (x : M) : ‖normGradSqFun (G i) (F i) x‖ ≤ c := by
    rw [Real.norm_eq_abs,abs_of_nonneg (normGradSqFun_nonneg _ _ _)]
    exact hi x
  have bound := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hnorm)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using bound)

end RicciFlow.VolumeDichotomy
