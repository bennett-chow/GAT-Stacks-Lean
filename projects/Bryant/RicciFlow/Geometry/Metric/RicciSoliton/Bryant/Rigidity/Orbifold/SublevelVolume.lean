/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.CanonicalVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Comparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ExponentialIntegrability

/-! # Sublevel volume and exponentially decreasing weights on the whole orbifold -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Nonnegativity of the potential converts properness into compact sublevels. -/
theorem SolitonEquations.compact_sublevels (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ)) (t : ℝ) : IsCompact {p : X | f p ≤ t} := by
  have he : {p : X | f p ≤ t} = f ⁻¹' Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨hs.potential_nonneg x, h⟩, fun h => h.2⟩
  rw [he]
  exact hproper.isCompact_preimage isCompact_Icc

namespace SmoothExterior

variable [SecondCountableTopology X] [T2Space X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T2Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space X] in
/-- A polynomial sublevel estimate recorded on the regular exterior transfers to the
whole orbifold. The missing compact core contributes its finite volume exactly once. -/
theorem global_sublevel_volume (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure model N E.metric).real
      {y : N | E.potential y ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ d) :
    ∃ K' ≥ 0, ∀ᶠ n : ℕ in atTop, g.volume.real {x : X | f x ≤ n + 1} ≤ K' * (n + 1 : ℝ) ^ d := by
  let μ := g.volume
  let ν := riemannianVolumeMeasure model N E.metric
  let _ : IsLocallyFiniteMeasure μ := g.hasVolume_volume.locallyFinite
  let V₀ := E.project.targetᶜ
  have he : V₀ = {x | f x ≤ E.threshold} := by ext x; simp [V₀, E.target_eq]
  have hfin : μ V₀ ≠ ⊤ := he ▸ (hs.compact_sublevels hproper _).measure_lt_top.ne
  refine ⟨K + μ.real V₀, add_nonneg hK ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hv] with n hn
  let S := {x : X | f x ≤ n + 1}
  have hS : MeasurableSet S := (isClosed_le f.continuous continuous_const).measurableSet
  have hpre : E.project ⁻¹' S = {y : N | E.potential y ≤ n + 1} := by
    ext y
    change f (E.project y) ≤ _ ↔ _
    rw [E.potential_project]
    rfl
  have hmap := E.map_volume g.hasVolume_volume
  change ν.map E.project = μ.restrict E.project.target at hmap
  have him := congrArg (fun l : Measure X => l S) hmap
  have hme := (E.project.isOpenEmbedding E.full_source).continuous.measurable
  change ν.map E.project S = μ.restrict E.project.target S at him
  rw [Measure.map_apply hme hS, Measure.restrict_apply hS, hpre] at him
  have hun : S = (S ∩ E.project.target) ∪ (S ∩ V₀) := by
    change S = (S ∩ E.project.target) ∪ (S ∩ E.project.targetᶜ)
    exact (inter_union_compl S E.project.target).symm
  have hr : μ.real (S ∩ E.project.target) = ν.real {y : N | E.potential y ≤ n + 1} :=
    congrArg ENNReal.toReal him.symm
  have hp : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    μ.real S ≤ μ.real (S ∩ E.project.target) + μ.real (S ∩ V₀) :=
      (congrArg μ.real hun).le.trans (measureReal_union_le _ _)
    _ ≤ K * (n + 1 : ℝ) ^ d + μ.real V₀ := add_le_add (hr.trans_le hn)
      (measureReal_mono inter_subset_right hfin)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right ENNReal.toReal_nonneg hp)

/-- The integrable weight used to pass from the global weighted square estimate to L¹. -/
theorem integrable_exp_neg_half (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure model N E.metric).real
      {y : N | E.potential y ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ d) :
    Integrable (fun x => Real.exp (-(f x / 2))) g.volume := by
  obtain ⟨K', hK', hvol⟩ := E.global_sublevel_volume hs hproper hK hv
  let _ : IsLocallyFiniteMeasure g.volume := g.hasVolume_volume.locallyFinite
  apply integrable_of_exp_decay_of_polynomial_volume g.volume f _ f.continuous
    ((f.continuous.div_const 2).neg.rexp) hs.potential_nonneg (hs.compact_sublevels hproper)
    (b := 1 / 2) (C := 1) (S := 0) (by norm_num) zero_le_one hK' d hvol
  intro p _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  apply le_of_eq
  congr 1
  change -(f p / 2) = -(1 / 2) * f p
  ring

end SmoothExterior
end BryantOrbifold
