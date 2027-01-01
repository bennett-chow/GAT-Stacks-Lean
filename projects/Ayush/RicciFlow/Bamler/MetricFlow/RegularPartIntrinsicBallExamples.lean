/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Bamler.MetricFlow.EuclideanFlow

/-!
# Proposition 9.17(c) by the flow-back route: non-vacuity

Witnesses for `RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall`.

## Unconditional

- On the shrinking round 2-sphere (`sphereFlow`, the identity chart `sphereChart`): the chart
  metrics `g'_s = |s| g₀` and `g'_t` are locally `2`-comparable in distance for `s < t` near `t`,
  on all of `S²` (`RegularChart.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul`, from
  the smoothness of the chart Ricci flow alone); chart worldlines `s ↦ φ_s(p)` give
  `WorldlineLink`s.
- On the one-point Euclidean flow `euclideanFlow 0 (-∞, 0)` (every slice is `ℝ⁰`):
  `transitionsTimeIndependent_euclideanFlow_zero` holds, and with `H`-concentration and
  intrinsicness every hypothesis of the conditional theorem
  `regularBallsAgree_of_transitionsTimeIndependent`, including `TransitionsTimeIndependent`, is
  discharged. The conclusion is trivial on this flow; the instance shows that the hypotheses are
  jointly satisfiable without any unproved statement.
- The abstract transport lemma `RicciFlow.Geometry.exists_rel_le_mul_eLength_of_path` applies to the
  identity relation on the unit interval.

## Modulo `LocalInitialRegularity` (K)

On the shrinking round 2-sphere, which is `H₂`-concentrated, intrinsic at every time and defined
over the left-open interval `(-∞, 0)`, the hypotheses of
`regularBallsAgree_of_localInitialRegularity` other than `LocalInitialRegularity` hold, and so
do those of `exists_flowBack` (with `K = X_t`, compact and regular), `WorldlineLink.eq_iff` and
`regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent` (with `K = X_t`). On a smooth flow
`d_{g_t} = d_t` holds anyway (`regularBallsAgree_sphereFlow`); these instances show that the
hypotheses are satisfiable together with the standing hypotheses, not that the conclusion is new
there.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Analysis.Heat Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- Every time of `(-∞, 0)` is a left-accumulation time of `(-∞, 0)`. -/
theorem isLeftAccumulationTime_Iio_ball (t : Iio (0 : ℝ)) :
    IsLeftAccumulationTime (Iio (0 : ℝ)) t :=
  isLeftAccumulationTime_of_ordConnected ordConnected_Iio t
    ⟨⟨(t : ℝ) - 1, show (t : ℝ) - 1 < 0 by linarith [mem_Iio.1 t.2]⟩,
      show (t : ℝ) - 1 < t by linarith⟩

/-- The relative interior of the identity chart contains every interval `[s, t]` of negative
times. -/
theorem Icc_subset_openTimes_sphereChart (s t : Iio (0 : ℝ)) :
    Icc (s : ℝ) t ⊆ sphereChart.openTimes := fun r hr =>
  ⟨show r < 0 by linarith [hr.2, mem_Iio.1 t.2], self_mem_nhdsWithin⟩

/-- **Non-vacuity of the uniform chart-metric comparison (unconditional)**: on the shrinking round
sphere, for `s < t` close to `t`, every point of `S²` has a neighbourhood on which
`d_{g'_t} ≤ 2 d_{g'_s}` for the identity chart. -/
example (t : Iio (0 : ℝ)) :
    ∀ᶠ s in 𝓝[<] (t : ℝ), ∀ p ∈ (univ : Set S2), ∃ N ∈ 𝓝 p, ∀ a ∈ N, ∀ b ∈ N,
      riemannianEDistOf (I := 𝓡 sphereChart.dim) (sphereChart.metric t) a b ≤
        ENNReal.ofReal 2 * riemannianEDistOf (I := 𝓡 sphereChart.dim) (sphereChart.metric s) a b :=
  sphereChart.eventually_forall_exists_mem_nhds_riemannianEDistOf_le_mul
    (c := (t : ℝ) - 1) (show (t : ℝ) - 1 < 0 by linarith [mem_Iio.1 t.2]) t.2
    (by linarith) (isCompact_univ : IsCompact (univ : Set S2)) one_lt_two

/-- **Non-vacuity of `WorldlineLink` (unconditional)**: the worldline of the identity chart links
`φ_t(p)` and `φ_s(p)` for all negative times `s ≤ t`. -/
example (s t : Iio (0 : ℝ)) (p : S2) :
    sphereFlow.WorldlineLink s t (sphereChart.slice ⟨t, t.2⟩ p) (sphereChart.slice ⟨s, s.2⟩ p) :=
  sphereChart.worldlineLink (Icc_subset_openTimes_sphereChart s t) s.2 t.2 p

/-- **Proposition 9.17(c) on the shrinking round sphere, from the flow-back theorem (K)**: the
standing hypotheses of `regularBallsAgree_of_localInitialRegularity` hold, so it applies modulo
`LocalInitialRegularity`. -/
example (hreg : LocalInitialRegularity.{0}) : sphereFlow.RegularBallsAgree :=
  regularBallsAgree_of_localInitialRegularity hreg isHConcentrated_sphereFlow
    isAlmostAlwaysIntrinsic_sphereFlow ordConnected_Iio forall_exists_lt_Iio

/-- **Non-vacuity of `WorldlineLink.eq_iff` (K)**: on the shrinking round sphere, modulo
`LocalInitialRegularity`, worldline points of the identity chart agree at time `t` if and only if
they agree at time `s ≤ t`. -/
example (hreg : LocalInitialRegularity.{0}) (s t : Iio (0 : ℝ)) (hst : s ≤ t) (p q : S2) :
    sphereChart.slice ⟨t, t.2⟩ p = sphereChart.slice ⟨t, t.2⟩ q ↔
      sphereChart.slice ⟨s, s.2⟩ p = sphereChart.slice ⟨s, s.2⟩ q :=
  WorldlineLink.eq_iff (transitionsTimeIndependent_of_isHConcentrated hreg
    isHConcentrated_sphereFlow) hst
    (sphereChart.worldlineLink (Icc_subset_openTimes_sphereChart s t) s.2 t.2 p)
    (sphereChart.worldlineLink (Icc_subset_openTimes_sphereChart s t) s.2 t.2 q)

/-- **Non-vacuity of `exists_flowBack` (K)**: on the shrinking round sphere, modulo
`LocalInitialRegularity`, every slice (compact and regular) flows back. -/
example (hreg : LocalInitialRegularity.{0}) (t : Iio (0 : ℝ)) {L : ℝ} (hL : 1 < L) :
    ∃ τ : Iio (0 : ℝ), τ < t ∧ ∃ Q : Set sphereFlow.SpaceTime, IsCompact Q ∧
      Q ⊆ sphereFlow.regularPart ∧
      (∀ y : sphereFlow.Slice t, (⟨t, y⟩ : sphereFlow.SpaceTime) ∈ Q → y ∈ univ) ∧
      ∀ s : Iio (0 : ℝ), τ < s → s < t →
        (∀ a ∈ (univ : Set (sphereFlow.Slice t)), ∀ w, sphereFlow.WorldlineLink s t a w →
          (⟨s, w⟩ : sphereFlow.SpaceTime) ∈ Q) ∧
        ∃ S : Set (sphereFlow.Slice s), IsCompact S ∧
          (∀ a ∈ (univ : Set (sphereFlow.Slice t)), ∀ w, sphereFlow.WorldlineLink s t a w →
            w ∈ S) ∧
          ∀ w ∈ S, ∃ N : Set (sphereFlow.Slice s), IsOpen N ∧ w ∈ N ∧ ∀ w₁ ∈ N, ∀ w₂ ∈ N, ∀ a₁,
            sphereFlow.WorldlineLink s t a₁ w₁ → ∃ a₂, sphereFlow.WorldlineLink s t a₂ w₂ ∧
              sphereFlow.regularSliceEDist t a₁ a₂ ≤ ENNReal.ofReal L * edist w₁ w₂ :=
  have : CompactSpace (sphereFlow.Slice t) := RiemannianSlice.instCompactSpace (flow t)
  exists_flowBack (transitionsTimeIndependent_of_isHConcentrated hreg isHConcentrated_sphereFlow)
    ordConnected_Iio isLeftAccumulationTime_Iio_ball isCompact_univ
    (fun _ _ => regularPart_sphereFlow ▸ mem_univ _) hL

/-- **Non-vacuity of the flow-back estimate (K)**: on the shrinking round sphere, modulo
`LocalInitialRegularity`, the hypotheses of
`regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent` hold with `K = X_t` and any radius
`r > L d_t(x, y)`. -/
example (hreg : LocalInitialRegularity.{0}) (t : Iio (0 : ℝ)) (x y : sphereFlow.Slice t) {L : ℝ}
    (hL : 1 < L) : sphereFlow.regularSliceEDist t x y ≤ ENNReal.ofReal L * edist x y := by
  have : CompactSpace (sphereFlow.Slice t) := RiemannianSlice.instCompactSpace (flow t)
  have hfin : ENNReal.ofReal L * edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top x y)
  refine regularSliceEDist_le_mul_edist_of_transitionsTimeIndependent isHConcentrated_sphereFlow
    isAlmostAlwaysIntrinsic_sphereFlow ordConnected_Iio forall_exists_lt_Iio
    (transitionsTimeIndependent_of_isHConcentrated hreg isHConcentrated_sphereFlow)
    (regularPart_sphereFlow ▸ mem_univ _) (r := (ENNReal.ofReal L * edist x y).toReal + 1)
    isCompact_univ (fun _ _ => regularPart_sphereFlow ▸ mem_univ _) (fun _ _ => mem_univ _) hL ?_
  rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
  linarith

end Bamler.SmoothFlow.ShrinkingRoundSphere

namespace Bamler

/-- **Slice transitions of the one-point Euclidean flow are time independent (unconditional).**
Every slice of `euclideanFlow 0 I` is the point `ℝ⁰`, so any two chart points at a common time have
the same image and `χ` can be taken constant. -/
theorem transitionsTimeIndependent_euclideanFlow_zero {I : Set ℝ} :
    (euclideanFlow 0 I).TransitionsTimeIndependent := by
  have := RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  intro φ ψ y z t _ _ _
  refine ⟨fun _ => z, univ, univ_mem, I, self_mem_nhdsWithin, fun a _ s hsφ hsψ _ => ?_⟩
  rw [RegularChart.toSpaceTime_eq_iff_slice_eq]
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- **Joint satisfiability of the hypotheses of the conditional Proposition 9.17(c)
(unconditional)**: the one-point Euclidean flow over `(-∞, 0)` is `0`-concentrated, intrinsic and
has time-independent slice transitions, so `regularBallsAgree_of_transitionsTimeIndependent`
applies with every hypothesis discharged. -/
example : (euclideanFlow 0 (Iio (0 : ℝ))).RegularBallsAgree := by
  have hsub := RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  have hint : (euclideanFlow 0 (Iio (0 : ℝ))).IsIntrinsic := fun t =>
    @isLengthSpace_of_subsingleton _ _ (show Subsingleton ((euclideanFlow 0 (Iio 0)).Slice t)
      from hsub)
  exact regularBallsAgree_of_transitionsTimeIndependent (H := 0)
    (euclideanFlow_isHConcentrated 0 _ (by simp)) hint.isAlmostAlwaysIntrinsic ordConnected_Iio
    SmoothFlow.ShrinkingRoundSphere.forall_exists_lt_Iio
    transitionsTimeIndependent_euclideanFlow_zero

end Bamler

namespace RicciFlow.Geometry

/-- **Non-vacuity of the abstract transport lemma (unconditional)**: the identity relation on the
unit interval, with `D = d`, `L = 1`, `A = S = [0, 1]`, satisfies its hypotheses. -/
example : ∃ b : unitInterval, b = 0 ∧
    edist (0 : unitInterval) b ≤ 1 * (Path.refl (0 : unitInterval)).eLength :=
  exists_rel_le_mul_eLength_of_path (fun a b : unitInterval => edist a b) edist_triangle
    (fun a w => a = w) (A := univ) (S := univ) isCompact_univ (fun _ _ _ _ => mem_univ _)
    (fun _ _ => ⟨univ, isOpen_univ, mem_univ _, fun w₁ _ w₂ _ a₁ ha₁ =>
      ⟨w₂, rfl, by rw [ha₁, one_mul]⟩⟩)
    (a₀ := 0) (ρ := 1) (fun _ _ => mem_univ _) (edist_self _) rfl (Path.refl 0)
    (by simp)

end RicciFlow.Geometry
