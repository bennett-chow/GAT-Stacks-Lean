/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exhaustion of the proper shrinker potential converts uniform compact
sublevel integral bounds into global integrability of the critical weight. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform bounds for integrals of the inverse-square potential weight on
all potential sublevels imply its global integrability. -/
theorem normalizedGradientRicciSoliton_weight_integrable_of_sublevel_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hC : ∃ C : ℝ, ∀ L : ℝ,
      (∫ x in {x | f x ≤ L}, ((4 + f x) ^ 2)⁻¹
        ∂riemannianVolumeMeasure I M g) ≤ C) :
    Integrable (fun x => ((4 + f x) ^ 2)⁻¹) (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let w : M → ℝ := fun x => ((4 + f x) ^ 2)⁻¹
  let S : ℕ → Set M := fun n => {x | f x ≤ (n : ℝ)}
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hwcont : Continuous w := by
    exact ((continuous_const.add f.contMDiff.continuous).pow 2).inv₀
      (fun x => pow_ne_zero 2 (by
        change 4 + f x ≠ 0
        linarith [normalizedGradientRicciSoliton_potential_nonneg h x]))
  have hwnonneg (x : M) : 0 ≤ w x := inv_nonneg.mpr (sq_nonneg _)
  have hlocal (n : ℕ) : IntegrableOn w (S n) μ := by
    apply hwcont.continuousOn.integrableOn_compact
    exact normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h
      (normalizedGradientRicciSoliton_potential_isProperMap h) (n : ℝ)
  have hcover : (⋃ n : ℕ, S n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hdir : Directed (· ⊆ ·) S := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · intro x hx
      change f x ≤ (n : ℝ) at hx
      change f x ≤ ((max n m : ℕ) : ℝ)
      exact hx.trans (by exact_mod_cast le_max_left n m)
    · intro x hx
      change f x ≤ (m : ℝ) at hx
      change f x ≤ ((max n m : ℕ) : ℝ)
      exact hx.trans (by exact_mod_cast le_max_right n m)
  obtain ⟨C, hC⟩ := hC
  have hbound : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      (∫⁻ x, ENNReal.ofReal (w x) ∂μ) =
          ∫⁻ x in ⋃ n : ℕ, S n, ENNReal.ofReal (w x) ∂μ := by rw [hcover, Measure.restrict_univ]
      _ = ⨆ n : ℕ, ∫⁻ x in S n, ENNReal.ofReal (w x) ∂μ :=
        setLIntegral_iUnion_of_directed _ hdir
      _ ≤ ENNReal.ofReal C := by
        apply iSup_le
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hlocal n) (Eventually.of_forall hwnonneg)]
        exact ENNReal.ofReal_le_ofReal (hC (n : ℝ))
  refine ⟨hwcont.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hwnonneg)).2
  exact hbound.trans_lt ENNReal.ofReal_lt_top

end RicciFlow.VolumeDichotomy
