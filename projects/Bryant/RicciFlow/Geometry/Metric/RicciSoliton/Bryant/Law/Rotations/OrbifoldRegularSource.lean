/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.OrbifoldCutoff
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularPowerSolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicReplacement

/-! # Solving the cut-off angular forcing on the entire regular locus -/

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
/-- An end-supported field with a strictly superlinear drift defect on the
exterior admits a uniformly bounded drift correction on all regular points.
Its defect carries the original unweighted normalization of the exterior. -/
theorem exists_regular_correction [Nonempty A.regularOpen]
    (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ)) (T : RV) (Ug U : NV)
    (hT : ∀ y, mfderiv model model E.toRegular y (Ug y) = T (E.toRegular y))
    (hz : ∀ x : A.regularOpen, f x.val ≤ E.threshold + 1 → T x = 0)
    (heq : ∀ y, E.threshold + 2 ≤ E.potential y → Ug y = U y)
    {e t B : ℝ} (he : 0 < e) (hq : ∀ y, t ≤ E.potential y →
      let q := weightedVectorLaplacian E.metric (-E.potential) U y
      √(E.metric.inner y q q) ≤ B * (E.potential y) ^ (-e - 1)) :
    ∃ (S : RV) (J : ℝ), 0 < J ∧
      (∀ x, weightedVectorLaplacian g.regularMetric (-f.regularPotential) S x =
        weightedVectorLaplacian g.regularMetric (-f.regularPotential) T x) ∧
      ∀ x, √(g.regularMetric.inner x (S x) (S x)) ≤ J := by
  let Q := weightedVectorLaplacianSection g.regularMetric (-f.regularPotential) T
  let a := 2 * (1 + e)
  have hreg (p : X) (h : E.threshold + 1 ≤ f p) : A.Regular p :=
    E.regular _ (E.target_eq ▸ (show E.threshold < f p by linarith))
  have hzero (x : A.regularOpen) (hx : f x.val < E.threshold + 1) : Q x = 0 := by
    apply weightedVectorLaplacianSection_zero
    have hc := f.regularPotential.contMDiff.continuous
    filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := E.threshold + 1))
      hx] with z h
    exact hz z h.le
  let P := f.powerSource hp Q hreg hzero
  let t' := max t (E.threshold + 3)
  have htail (x : A.regularOpen) (hx : t' ≤ f.regularPotential x) :
      √(g.regularMetric.inner x (P x) (P x)) ≤ B * (f.regularPotential x) ^ (-e - 1) := by
    have ht : E.threshold + 3 ≤ f x.val := (le_max_right ..).trans hx
    obtain ⟨y, rfl⟩ := (E.mem_range_toRegular x).2 (by linarith)
    have hf : f.regularPotential (E.toRegular y) = E.potential y := E.potential_project y
    rw [hf] at hx ⊢
    let q := weightedVectorLaplacian E.metric (-E.potential) Ug y
    have ht' : E.threshold + 2 < E.potential y := by
      have h := (le_max_right ..).trans hx
      linarith only [show E.threshold + 3 ≤ E.potential y from h]
    have he' : ∀ᶠ z in 𝓝 y, Ug z = U z := by
      filter_upwards [(continuousAt_const (y := E.threshold + 2)).eventually_lt
        E.potential.contMDiff.continuous.continuousAt ht'] with z hz
      exact heq z hz.le
    have hL : q = weightedVectorLaplacian E.metric (-E.potential) U y :=
      weightedVectorLaplacian_congr_locally (-E.potential) _ _ he'
    have htq := local_isometry_weightedVector E.metric g.regularMetric E.toRegular
      E.toRegular_local E.toRegular_metric (-E.potential) (-f.regularPotential)
      (fun z => congrArg Neg.neg (E.potential_project z).symm) Ug T hT y
    have hqp : mfderiv model model E.toRegular y q = P (E.toRegular y) :=
      htq.trans (weightedVectorLaplacianSection_apply ..).symm
    rw [← hqp, ← E.toRegular_metric y q q, hL]
    exact hq y ((le_max_left ..).trans hx)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D, hD, hb⟩ := P.shifted_forcing_of_tail hs.regular ha he htail
  obtain ⟨S, hS, hbound⟩ := hs.exists_regular_power_solution hp Q hreg hzero he (le_refl a) hD hb
  refine ⟨S, 4 * D / e, by positivity, fun x => (hS x).trans (weightedVectorLaplacianSection_apply
    g.regularMetric (-f.regularPotential) T x), fun x => (hbound x).trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr he.le)
  dsimp only [a]
  linarith [show 0 ≤ f x.val from hs.regular.potential_nonneg x]

end BryantOrbifold.SmoothExterior
