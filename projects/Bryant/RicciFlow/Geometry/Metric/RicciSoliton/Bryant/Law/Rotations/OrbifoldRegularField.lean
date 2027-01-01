/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.OrbifoldRegularSource
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.SheetField

/-! # A harmonic replacement with bounded lifts at every deleted center -/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
open scoped Manifold ContDiff Topology

namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N] [T3Space N]
  (E : SmoothExterior g f N)
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯
local notation "NV" => Cₛ^∞⟮model; V, (TangentSpace model : N → Type _)⟯

set_option backward.isDefEq.respectTransparency false in
/-- The harmonic replacement on the smooth locus, its true pullback to the
exterior, and the uniform bounds needed for removing the isolated centers. -/
theorem exists_regular_harmonic_of_forcing [Nonempty A.regularOpen]
    (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ)) (U : NV)
    {e t B : ℝ} (he : 0 < e) (hq : ∀ y, t ≤ E.potential y →
      let q := weightedVectorLaplacian E.metric (-E.potential) U y
      √(E.metric.inner y q q) ≤ B * (E.potential y) ^ (-e - 1)) :
    ∃ (W : RV) (Ug S : NV) (J : ℝ), 0 < J ∧
      (∀ x, weightedVectorLaplacian g.regularMetric (-f.regularPotential) W x = 0) ∧
      (∀ p : X, ¬ A.Regular p → ∀ᶠ z in 𝓝 (A.chart p).origin,
        √((g.lift p).inner z (A.rawChartField p W z) (A.rawChartField p W z)) ≤ J) ∧
      pullTangent E.toRegular E.toRegular_local W = Ug + (-1 : ℝ) • S ∧
      (∀ y, E.threshold + 2 ≤ E.potential y → Ug y = U y) ∧
      (∀ y, weightedVectorLaplacian E.metric (-E.potential) S y =
        weightedVectorLaplacian E.metric (-E.potential) Ug y) ∧
      ∀ y, √(E.metric.inner y (S y) (S y)) ≤ J := by
  obtain ⟨T, Ug, hT, hz, heq⟩ := E.exists_regular_cutoff U
  obtain ⟨R, J, hJ, hR, hb⟩ := E.exists_regular_correction hs hp T Ug U hT hz heq he hq
  let W := T + (-1 : ℝ) • R
  let S := pullTangent E.toRegular E.toRegular_local R
  have hpush := mfderiv_pullTangent E.toRegular E.toRegular_local R
  refine ⟨W, Ug, S, J, hJ, fun x => ?_, fun p hsing => ?_, ?_, heq, fun y => ?_, fun y => ?_⟩
  · rw [show W = T + (-1 : ℝ) • R from rfl, weightedVectorLaplacian_add_smul, hR]
    simp
  · have hlow : f p ≤ E.threshold := le_of_not_gt fun h =>
      hsing (E.regular p (E.target_eq ▸ h))
    have hc := f.continuous.comp (A.chart p).continuous_project
    have hp' : f ((A.chart p).project (A.chart p).origin) < E.threshold + 1 := by
      rw [A.center]
      linarith
    filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := E.threshold + 1))
      hp'] with z hlow'
    by_cases hr : z ∈ A.regularSheet p
    · let r : A.regularSheet p := ⟨z, hr⟩
      rw [g.rawChartField_length W p r]
      let x := A.sheetMap p r
      have hx : T x = 0 := hz x hlow'.le
      have hW : W x = -(R x) := by
        change T x + (-1 : ℝ) • R x = -(R x)
        rw [hx, zero_add, neg_one_smul]
      change √(g.regularMetric.inner x (W x) (W x)) ≤ J
      rw [hW]
      simpa using hb x
    · have hu : A.rawChartField p W z = 0 := dite_eq_right hr
      simpa only [hu, map_zero, zero_apply, Real.sqrt_zero] using hJ.le
  · ext y
    apply ((E.toRegular_local y).mfderivToContinuousLinearEquiv (by simp)).injective
    change mfderiv model model E.toRegular y (pullTangent E.toRegular E.toRegular_local W y) =
      mfderiv model model E.toRegular y (Ug y + (-1 : ℝ) • S y)
    rw [mfderiv_pullTangent, map_add, map_smul, hT, hpush]
    rfl
  · let L := mfderiv model model E.toRegular y
    have h (Y : NV) (Z : RV) (hYZ : ∀ v, mfderiv model model E.toRegular v (Y v) =
        Z (E.toRegular v)) :
        L (weightedVectorLaplacian E.metric (-E.potential) Y y) =
          weightedVectorLaplacian g.regularMetric (-f.regularPotential) Z (E.toRegular y) :=
      local_isometry_weightedVector _ _ _ E.toRegular_local E.toRegular_metric
        (-E.potential) (-f.regularPotential)
        (fun v => congrArg Neg.neg (E.potential_project v).symm)
        Y Z hYZ y
    exact ((E.toRegular_local y).mfderivToContinuousLinearEquiv (by simp)).injective
      ((h S R hpush).trans ((hR _).trans (h Ug T hT).symm))
  · rw [E.toRegular_metric y (S y) (S y), hpush]
    exact hb _

end BryantOrbifold.SmoothExterior
