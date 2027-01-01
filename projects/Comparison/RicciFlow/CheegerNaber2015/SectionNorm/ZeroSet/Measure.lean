import RicciFlow.CheegerNaber2015.SectionNorm.ZeroSet.WeakCutoff
import RicciFlow.CheegerNaber2015.SectionNorm.MeasureOrder

/-! First-order locality of a measure represented by smooth energy-bounded approximants. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Analysis.CutoffProfile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A measure-valued Laplacian vanishes on the zero set of a smooth common
upper bound for the squared gradients of its smooth weak approximants. -/
theorem restrict_eq_on_zero_energy_of_laplacian_approximants
    (g : SmoothRiemannianMetric I M) (q : M → ℝ) (a : C^∞⟮I, M; ℝ⟯) (ha : ∀ x, 0 ≤ a x)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (hu : ∀ i x, normGradSqFun g (u i) x ≤ a x)
    (happrox : ∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (ψ : M → ℝ) →
      Tendsto (fun i => ∫ x, u i x * ΔG g ψ x ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, q x * ΔG g ψ x ∂riemannianVolumeMeasure I M g)))
    {P N : Measure M} [P.Regular] [N.Regular]
    (hpair : ∀ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (ψ : M → ℝ) →
      (∫ x, q x * ΔG g ψ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, ψ x ∂P) - ∫ x, ψ x ∂N) :
    P.restrict {x | a x = 0} = N.restrict {x | a x = 0} := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have heq (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) (hφ0 : ∀ x, 0 ≤ φ x) :
      (∫ x in {y | a y = 0}, φ x ∂P) = ∫ x in {y | a y = 0}, φ x ∂N := by
    let ψ (j : ℕ) : C^∞⟮I, M; ℝ⟯ := ⟨fun x => φ x * scaled (ε j) (a x),
      φ.contMDiff.mul ((scaled_contDiff _).contMDiff.comp a.contMDiff)⟩
    have hleft := tendsto_laplacian_test_cutoff_of_approx_gradient_bound g q a ha u hu
      happrox φ hc hφ0 hε hε0
    have hP := tendsto_integral_energy_cutoff_zero_set (μ := P) a.contMDiff.continuous ha
      φ.contMDiff.continuous hc hε hε0
    have hN := tendsto_integral_energy_cutoff_zero_set (μ := N) a.contMDiff.continuous ha
      φ.contMDiff.continuous hc hε hε0
    have hr := (hP.sub hN).congr
      (fun j => (hpair (ψ j) (show HasCompactSupport (ψ j : M → ℝ) from hc.mul_right)).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hr hleft)
  exact le_antisymm
    (measure_le_of_integral_le_nonneg_smooth_compact (fun φ hc hφ => (heq φ hc hφ).le))
    (measure_le_of_integral_le_nonneg_smooth_compact (fun φ hc hφ => (heq φ hc hφ).ge))

end DifferentialGeometry
