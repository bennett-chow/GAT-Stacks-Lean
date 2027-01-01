/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.DriftDivergence

/-! # Global Liouville supplies the radial constant on the regular exterior -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] {E : SmoothExterior g f N}
  {C : NormalEndChart E.metric E.potential} {K : V →L[ℝ] V}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
local notation "L∞" => comap (norm : V → ℝ) atTop

omit [SecondCountableTopology X] [T3Space N] [SigmaCompactSpace N] in
/-- The compact core bounds a continuous global scalar once its end pullback is
bounded. Neither the core nor the end is required to be a single coordinate chart. -/
theorem SmoothExterior.bounded_of_tail (E : SmoothExterior g f N)
    (C : NormalEndChart E.metric E.potential) (F : X → ℝ) (hF : Continuous F)
    (hc : ∀ t : ℝ, IsCompact {p : X | f p ≤ t}) {B : ℝ}
    (hB : ∀ᶠ x in L∞, |F (E.project (C.chart x))| ≤ B) : ∃ Q ≥ 0, ∀ p, |F p| ≤ Q := by
  obtain ⟨S, hS⟩ := C.tail_to_potential (P := fun y => |F (E.project y)| ≤ B) hB
  let T := max (E.threshold + 1) S
  obtain ⟨L, hL⟩ := (hc T).bddAbove_image hF.abs.continuousOn
  refine ⟨max 0 (max B L), le_max_left .., fun p => ?_⟩
  by_cases hp : f p ≤ T
  · exact (hL ⟨p, hp, rfl⟩).trans ((le_max_right ..).trans (le_max_right ..))
  · have hgt := lt_of_not_ge hp
    have hE : p ∈ E.project.target :=
      E.target_eq ▸ (lt_add_one E.threshold).trans ((le_max_left ..).trans_lt hgt)
    have hs : S ≤ E.potential (E.project.symm p) := by
      rw [E.potential_symm hE]
      exact (le_max_right ..).trans hgt.le
    have he := hS (E.project.symm p) hs
    rw [E.project.right_inv hE] at he
    exact he.trans ((le_max_left ..).trans (le_max_right ..))

namespace LawRotation
variable (D : LawRotation E C K)

theorem drift_bounded (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    (hK : ∀ z : V, inner ℝ z (K z) = 0) : ∃ B ≥ 0, ∀ p, |D.drift hs p| ≤ B := by
  let hE := E.soliton hs
  let U := D.onExterior
  obtain ⟨B, hB, hclose⟩ := U.corrected_close_of_chart hE
  obtain ⟨L, hdiv⟩ := U.corrected_divergence_bounded_of_chart hE
  have hsrc : ∀ᶠ x in L∞, x ∈ C.chart.source :=
    (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx => (C.source_iff x).mpr hx
  apply E.bounded_of_tail C (D.drift hs) (D.drift hs).continuous (hs.compact_sublevels hproper)
    (B := L + B)
  filter_upwards [hclose, hdiv, hsrc] with x hc hd hxs
  let y := C.chart x
  have hgrad : normGradSqFun E.metric E.potential y ≤ 1 := by
    rw [normGradSqFun_def]
    linarith only [hE.hamilton y, hE.scalar_pos y]
  have ha := abs_action_le_of_tangent_approximation E.metric E.potential y (U.corrected y)
    (C.rotationLift K y) hB hgrad (C.rotationLift_tangent hK hxs) hc
  rw [D.drift_project hs]
  exact (abs_add_le _ _).trans (add_le_add hd ha)

/-- The same real number controls the action of the corrected rotation at every point
of the smooth exterior, even when the chosen end has no complete smooth extension. -/
theorem exists_constant [ConnectedSpace X] (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ)) (hK : ∀ z : V, inner ℝ z (K z) = 0)
    (hL : ∀ p, LawStrainStability (g.lift p) (f.lift p)) :
    ∃ c : ℝ, ∀ y : N, mvfderiv model E.potential y (D.onExterior.corrected y) =
      c - divergenceG E.metric D.onExterior.corrected y := by
  obtain ⟨B, hB, hb⟩ := D.drift_bounded hs hproper hK
  obtain ⟨c, hc⟩ := bounded_drift_harmonic_eq_const hs (hs.compact_sublevels hproper)
    (D.drift hs) (D.drift_harmonic hs hL) hB hb
  refine ⟨c, fun y => ?_⟩
  have he := hc (E.project y)
  rw [D.drift_project hs] at he
  change divergenceG E.metric D.onExterior.corrected y +
    mvfderiv model E.potential y (D.onExterior.corrected y) = c at he
  linarith only [he]

end LawRotation

/-- Restriction of the finite decaying weight to the ordinary exterior volume used
in the weak coordinate analysis. -/
theorem SmoothExterior.integrable_exp_neg_half_onExterior [T2Space X] (E : SmoothExterior g f N)
    (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure model N E.metric).real
      {y : N | E.potential y ≤ n + 1} ≤ L * (n + 1 : ℝ) ^ d) :
    Integrable (fun y => Real.exp (-(E.potential y / 2)))
      (riemannianVolumeMeasure model N E.metric) := by
  have h := (E.integrable_exp_neg_half hs hproper hL hv).integrableOn (s := E.project.target)
  rw [IntegrableOn, ← E.map_volume g.hasVolume_volume,
    (E.project.isOpenEmbedding E.full_source).measurableEmbedding.integrable_map_iff] at h
  change Integrable (fun y : N => Real.exp (-(f (E.project y) / 2))) _ at h
  simp only [E.potential_project] at h
  exact h

end BryantOrbifold
