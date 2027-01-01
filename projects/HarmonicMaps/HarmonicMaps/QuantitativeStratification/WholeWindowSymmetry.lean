/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.OrthogonalPlaneCompactness
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureCompactness
import HarmonicMaps.QuantitativeStratification.TangentialEnergyMeasure
import HarmonicMaps.QuantitativeStratification.TangentialEnergyBallLaw
import HarmonicMaps.QuantitativeStratification.TangentialEnergyPlaneContinuity
import HarmonicMaps.QuantitativeStratification.WeightedSymmetryEnergy
import HarmonicMaps.Analysis.Sobolev.OuterBoundaryNullity
import HarmonicMaps.MeasureTheory.RadialBallBoundary
import HarmonicMaps.MeasureTheory.BallMassNormalization
import HarmonicMaps.MeasureTheory.NormalizedMovingBallLimits
import HarmonicMaps.QuantitativeStratification.TangentialEnergyVanishing
import HarmonicMaps.QuantitativeStratification.SymmetryEnergyVanishing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Uniform symmetry transfer to the whole source ball

Actual stationary Sobolev maps on B10 have a common transfer threshold,
independent of both plane ranks and finite target dimension. The same measured
plane is retained for centers in closed B4 and radii bounded below positively
and above by4. Small full-source radial error is an explicit hypothesis.

The proof passes actual total and tangential energy measures to limits,
retaining concentration. Outer-boundary nullity, center equality and normalized
moving-ball limits justify the compactness contradiction. A finite minimum over
both ranks gives the natural arbitrary-plane primary. Positive propagation of
the same plane is a thin specialization, not a second compactness argument.

Source: Chow--Jiang--Naber, Chapter4, `t:symmetry_transfer:whole_ball` and
`c:symmetry_transfer:positive_whole_ball`, working book v55. These results are
analytic inputs to Chapter9; they do not establish annular existence or packing.
-/
open MeasureTheory Filter Set Metric
open scoped Topology BoundedContinuousFunction
noncomputable section

namespace Submodule

/-- Private assembly mechanic: a convergent sequence of points whose normal
components vanish belongs in the projection-norm limit plane. No rank or finite
dimension is needed, beyond the existence of the stated orthogonal projections. -/
private theorem mem_of_tendsto_starProjection_of_normal_norm_tendsto_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Ps : ℕ → Submodule ℝ V) (P : Submodule ℝ V)
    [∀ i, (Ps i).HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (hP : Tendsto (fun i => (Ps i).starProjection) atTop (𝓝 P.starProjection))
    {xs : ℕ → V} {x : V} (hx : Tendsto xs atTop (𝓝 x))
    (hn : Tendsto (fun i => ‖(Ps i)ᗮ.starProjection (xs i)‖) atTop (𝓝 0)) :
    x ∈ P := by
  have hp : Tendsto (fun i => (Ps i).starProjection (xs i)) atTop
      (𝓝 (P.starProjection x)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.continuousAt.tendsto.comp
      (hP.prodMk_nhds hx)
  have hnorm : Tendsto (fun i => ‖(Ps i)ᗮ.starProjection (xs i)‖) atTop
      (𝓝 ‖x - P.starProjection x‖) := by
    simpa only [starProjection_orthogonal_val] using (hx.sub hp).norm
  have hz : ‖x - P.starProjection x‖ = 0 := tendsto_nhds_unique hnorm hn
  exact P.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

end Submodule

namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem exists_subsequence_wholeWindow_data
    {Ω : Set E} {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun y => us i y j) Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ}
    (henergy : ∀ i, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ Λ)
    (Ps Qs : ℕ → Submodule ℝ E) {k l : ℕ}
    (hPrank : ∀ i, Module.finrank ℝ (Ps i) = k)
    (hQrank : ∀ i, Module.finrank ℝ (Qs i) = l)
    (xs : ℕ → E) (rs : ℕ → ℝ) {A τ B : ℝ}
    (hxs : ∀ i, xs i ∈ closedBall (0 : E) A)
    (hrs : ∀ i, rs i ∈ Icc τ B) :
    ∃ P Q : Submodule ℝ E, Module.finrank ℝ P = k ∧ Module.finrank ℝ Q = l ∧
      ∃ x ∈ closedBall (0 : E) A, ∃ r ∈ Icc τ B,
      ∃ μ νP νQ : FiniteMeasure E, ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => (Ps (s i)).starProjection) atTop (𝓝 P.starProjection) ∧
        Tendsto (fun i => (Qs (s i)).starProjection) atTop (𝓝 Q.starProjection) ∧
        Tendsto (fun i => xs (s i)) atTop (𝓝 x) ∧
        Tendsto (fun i => rs (s i)) atTop (𝓝 r) ∧
        Tendsto (fun i => weakEnergyMeasure (hus (s i))) atTop (𝓝 μ) ∧
        Tendsto (fun i => weakTangentialEnergyMeasure (hus (s i)) P) atTop (𝓝 νP) ∧
        Tendsto (fun i => weakTangentialEnergyMeasure (hus (s i)) Q) atTop (𝓝 νQ) := by
  obtain ⟨P, hPdim, s₁, hs₁, hP⟩ :=
    Submodule.exists_subsequence_tendsto_starProjection_of_finrank_eq Ps hPrank
  obtain ⟨Q, hQdim, s₂, hs₂, hQ⟩ :=
    Submodule.exists_subsequence_tendsto_starProjection_of_finrank_eq
      (fun i => Qs (s₁ i)) (fun i => hQrank (s₁ i))
  obtain ⟨x, hx, s₃, hs₃, hxl⟩ := (isCompact_closedBall (0 : E) A).tendsto_subseq
    (fun i => hxs (s₁ (s₂ i)))
  obtain ⟨r, hr, s₄, hs₄, hrl⟩ := isCompact_Icc.tendsto_subseq
    (fun i => hrs (s₁ (s₂ (s₃ i))))
  let a := s₁ ∘ s₂ ∘ s₃ ∘ s₄
  obtain ⟨μ, _, _, s₅, hs₅, hμ⟩ :=
    exists_subsequence_tendsto_weakEnergyMeasure_varying_target
      (fun i => hus (a i)) hΩ (fun i => henergy (a i))
  obtain ⟨νP, _, _, s₆, hs₆, hνP⟩ :=
    exists_subsequence_tendsto_weakTangentialEnergyMeasure
      (fun i => hus (a (s₅ i))) (fun _ => P) hΩ
      (fun i => henergy (a (s₅ i)))
  obtain ⟨νQ, _, _, s₇, hs₇, hνQ⟩ :=
    exists_subsequence_tendsto_weakTangentialEnergyMeasure
      (fun i => hus (a (s₅ (s₆ i)))) (fun _ => Q) hΩ
      (fun i => henergy (a (s₅ (s₆ i))))
  let s := a ∘ s₅ ∘ s₆ ∘ s₇
  refine ⟨P, Q, hPdim, hQdim, x, hx, r, hr, μ, νP, νQ, s,
    hs₁.comp (hs₂.comp (hs₃.comp (hs₄.comp (hs₅.comp (hs₆.comp hs₇))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [s, a, Function.comp_def] using
      hP.comp (hs₂.comp (hs₃.comp (hs₄.comp (hs₅.comp (hs₆.comp hs₇))))).tendsto_atTop
  · simpa only [s, a, Function.comp_def] using
      hQ.comp (hs₃.comp (hs₄.comp (hs₅.comp (hs₆.comp hs₇)))).tendsto_atTop
  · simpa only [s, a, Function.comp_def] using
      hxl.comp (hs₄.comp (hs₅.comp (hs₆.comp hs₇))).tendsto_atTop
  · simpa only [s, a, Function.comp_def] using
      hrl.comp (hs₅.comp (hs₆.comp hs₇)).tendsto_atTop
  · simpa only [s, Function.comp_def] using
      hμ.comp (hs₆.comp hs₇).tendsto_atTop
  · simpa only [s, Function.comp_def] using hνP.comp hs₇.tendsto_atTop
  · simpa only [s, Function.comp_def] using hνQ


private theorem whole_window_segment_ball_subset
    {x : E} (hx : ‖x‖ ≤ 4) {s : ℝ} (hs : s ≤ 5)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ball (0 + t • (x - 0)) s ⊆ ball (0 : E) 10 := by
  have hc : ‖t • x‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      t * ‖x‖ ≤ 1 * 4 := mul_le_mul ht.2 hx (norm_nonneg _) (by norm_num)
      _ = 4 := one_mul _
  simp only [zero_add, sub_zero]
  intro y hy
  have hy' : dist y (t • x) < s := hy
  have htriangle := dist_triangle y (t • x) (0 : E)
  change dist y 0 < 10
  have hcenter : dist (t • x) 0 ≤ 4 := by simpa only [dist_zero_right] using hc
  linarith

/-- Private sequence comparison used by the compactness contradiction.
The actual total and fixed-Q measures are compactness outputs; whole-L vanishing
is the output of the separate inner-to-whole producer. No rank constraint,
limiting map, sphere-nullity, normalization identity or desired outer-score
bound is assumed. All target dimensions may vary. -/
private theorem eventually_weakSymmetryEnergy_lt_three_mul_of_inner_bound
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun y => us i y j) (ball (0 : E) 10))
    (hstationary : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ))
    (Q : Submodule ℝ E)
    (hν : Tendsto (fun i => weakTangentialEnergyMeasure (hus i) Q) atTop (𝓝 ν))
    (Qs : ℕ → Submodule ℝ E)
    (hQ : Tendsto (fun i => (Qs i).starProjection) atTop (𝓝 Q.starProjection))
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      weakTangentialEnergyDensity (hus i) L y) atTop (𝓝 0))
    (hrad : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      ‖weakDifferential (hus i) y y‖ ^ 2) atTop (𝓝 0))
    {x : E} (hxL : x ∈ L) (hxnorm : ‖x‖ ≤ 4)
    (xs : ℕ → E) (hx : Tendsto xs atTop (𝓝 x))
    (rs : ℕ → ℝ) {r : ℝ} (hr : Tendsto rs atTop (𝓝 r))
    (hrpos : 0 < r) (hrs : ∀ i, rs i ≤ 4)
    {ε : ℝ} (hε : 0 < ε)
    (hinner : ∀ i, weakSymmetryEnergy (hus i) (Qs i) (xs i) (rs i) ≤ ε) :
    ∀ᶠ i in atTop, weakSymmetryEnergy (hus i) (Qs i) 0 10 < 3 * ε := by
  have hr4 : r ≤ 4 := le_of_tendsto hr (Eventually.of_forall hrs)
  have hrad0 : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      ‖weakDifferential (hus i) y (y - 0)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_zero] using hrad
  have hcenter (s : ℝ) (hs : 0 < s) (hs5 : s ≤ 5) :
      (ν : Measure E).real (ball x s) = (ν : Measure E).real (ball 0 s) :=
    measureReal_ball_tangential_energy_limit_center_eq hus hstationary
      isOpen_ball isBounded_ball hμ Q hν L htan 0 x
      (by simpa only [sub_zero] using hxL) hrad0 hs
      (whole_window_segment_ball_subset hxnorm hs5)
  have hlocalLaw (s : ℝ) (hs : 0 < s) (hs5 : s ≤ 5) :
      (ν : Measure E).real (ball x s) =
        (s / 5) ^ ((d : ℝ) - 2) * (ν : Measure E).real (ball x 5) := by
    rw [hcenter s hs hs5, hcenter 5 (by norm_num) le_rfl]
    exact measureReal_ball_tangential_energy_limit_eq hus hstationary hμ Q hν
      hrad hs hs5 (by norm_num)
  have hnull : (ν : Measure E) (sphere x r) = 0 :=
    measure_sphere_eq_zero_of_measureReal_ball_rpow x hrpos
      (hr4.trans_lt (by norm_num : (4 : ℝ) < 5)) hlocalLaw
  have hνmoving : Tendsto
      (fun i => weakTangentialEnergyMeasure (hus i) (Qs i)) atTop (𝓝 ν) :=
    tendsto_weakTangentialEnergyMeasure_of_tendsto_starProjection hus hμ Qs Q hQ hν
  -- The same normalized limit is compared on the inner and outer balls.
  let A : ℝ := (10 : ℝ) ^ 2 * (ν : Measure E).real (ball (0 : E) 10) /
    volume.real (ball (0 : E) 10)
  have hnormalize : r ^ 2 * (ν : Measure E).real (ball x r) /
      volume.real (ball x r) = A := by
    apply Measure.sq_mul_measureReal_ball_div_eq_of_rpow
      (ν : Measure E) volume hrpos (by norm_num : (0 : ℝ) < 10)
    rw [hcenter r hrpos (hr4.trans (by norm_num : (4 : ℝ) ≤ 5))]
    simpa only [finrank_euclideanSpace_fin] using
      measureReal_ball_tangential_energy_limit_eq hus hstationary hμ Q hν hrad
        hrpos (hr4.trans (by norm_num : (4 : ℝ) ≤ 10)) le_rfl
  have hnormalized : Tendsto (fun i => (rs i) ^ 2 *
      (weakTangentialEnergyMeasure (hus i) (Qs i) : Measure E).real
        (ball (xs i) (rs i)) / volume.real (ball (xs i) (rs i))) atTop (𝓝 A) := by
    rw [← hnormalize]
    exact FiniteMeasure.tendsto_sq_mul_measureReal_ball_div_of_null_sphere
      volume hνmoving hx hr hrpos hnull
  have hballs : ∀ᶠ i in atTop, ball (xs i) (rs i) ⊆ ball (0 : E) 10 := by
    filter_upwards [(hx.norm).eventually_lt_const
      (hxnorm.trans_lt (by norm_num : (4 : ℝ) < 5))] with i hi
    intro y hy
    have hy' : dist y (xs i) < rs i := hy
    have hh := dist_triangle y (xs i) (0 : E)
    have hxi : dist (xs i) 0 < 5 := by simpa only [dist_zero_right] using hi
    change dist y 0 < 10
    linarith [hrs i]
  have hA : A ≤ ε := by
    apply le_of_tendsto hnormalized
    filter_upwards [hballs] with i hi
    have hscore := sq_mul_tangential_average_le_weakSymmetryEnergy
      (hus i) (Qs i) (xs i) hi
    rw [weakTangentialEnergyMeasure_real_of_subset (hus i) (Qs i)
      measurableSet_ball hi]
    calc
      _ = (rs i) ^ 2 *
          (⨍ y in ball (xs i) (rs i), weakTangentialEnergyDensity (hus i) (Qs i) y) := by
        rw [setAverage_eq, smul_eq_mul]
        ring
      _ ≤ ε := hscore.trans (hinner i)
  -- Boundary nullity identifies total mass with the open outer-ball mass.
  have hdom : (ν : Measure E) ≤ (μ : Measure E) :=
    FiniteMeasure.le_of_tendsto_of_le hν hμ
      (fun i => weakTangentialEnergyMeasure_le_weakEnergyMeasure (hus i) Q)
  have hμcomp : (μ : Measure E) (ball (0 : E) 10)ᶜ = 0 :=
    measure_compl_ball_eq_zero_of_tendsto_weakEnergyMeasure
      (by norm_num : (0 : ℝ) < 10) hus hstationary hμ hrad0
  have hνcomp : (ν : Measure E) (ball (0 : E) 10)ᶜ = 0 :=
    le_antisymm ((hdom _).trans_eq hμcomp) bot_le
  have hmassEq : (ν : Measure E).real univ =
      (ν : Measure E).real (ball (0 : E) 10) := by
    have hh := measureReal_add_measureReal_compl (μ := (ν : Measure E))
      (s := ball (0 : E) 10) measurableSet_ball
    have hc : (ν : Measure E).real (ball (0 : E) 10)ᶜ = 0 := by
      rw [measureReal_def, hνcomp, ENNReal.toReal_zero]
    simpa only [hc, add_zero] using hh.symm
  have hmass : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      weakTangentialEnergyDensity (hus i) (Qs i) y) atTop
      (𝓝 ((ν : Measure E).real (ball (0 : E) 10))) := by
    simpa only [integral_weakTangentialEnergyMeasure, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one, integral_const, smul_eq_mul,
      weakTangentialEnergyMeasure_real_univ, hmassEq] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hνmoving (1 : E →ᵇ ℝ)
  have houterT : Tendsto (fun i => (10 : ℝ) ^ 2 *
      (⨍ y in ball (0 : E) 10, weakTangentialEnergyDensity (hus i) (Qs i) y))
      atTop (𝓝 A) := by
    have hh := (hmass.const_mul ((10 : ℝ) ^ 2)).div_const
      (volume.real (ball (0 : E) 10))
    convert hh using 1
    funext i
    rw [setAverage_eq, smul_eq_mul]
    ring
  have houterR : Tendsto (fun i => ⨍ y in ball (0 : E) 10,
      ‖weakDifferential (hus i) y y‖ ^ 2) atTop (𝓝 0) := by
    simpa only [setAverage_eq, smul_eq_mul, mul_zero] using
      hrad.const_mul ((volume.real (ball (0 : E) 10))⁻¹)
  have hbound : Tendsto (fun i => (5 / 2 : ℝ) *
      ((10 : ℝ) ^ 2 * (⨍ y in ball (0 : E) 10,
        weakTangentialEnergyDensity (hus i) (Qs i) y)) +
      3 * (⨍ y in ball (0 : E) 10, ‖weakDifferential (hus i) y y‖ ^ 2))
      atTop (𝓝 ((5 / 2 : ℝ) * A)) := by
    simpa only [mul_zero, add_zero] using
      (houterT.const_mul (5 / 2 : ℝ)).add (houterR.const_mul 3)
  have hstrict : (5 / 2 : ℝ) * A < 3 * ε := by nlinarith [hA]
  filter_upwards [hbound.eventually_lt_const hstrict] with i hi
  have hweighted := weakSymmetryEnergy_le_weighted_tangential_add_radial
    (hus i) (Qs i) (0 : E) (r := 10) (β := 1 / 2)
    (by norm_num) (Subset.refl _)
  have hscore : weakSymmetryEnergy (hus i) (Qs i) 0 10 ≤
      (5 / 2 : ℝ) * ((10 : ℝ) ^ 2 * (⨍ y in ball (0 : E) 10,
        weakTangentialEnergyDensity (hus i) (Qs i) y)) +
      3 * (⨍ y in ball (0 : E) 10, ‖weakDifferential (hus i) y y‖ ^ 2) := by
    simpa only [sub_zero, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
      show (1 : ℝ) + (1 / 2 : ℝ)⁻¹ = 3 by norm_num, mul_assoc] using hweighted
  exact hscore.trans_lt hi


/-- With a full-source radial error bound, sufficiently small inner symmetry
and distance to its plane force transfer of any measured plane's local
symmetry to the outer source ball. The target dimension is arbitrary after the
threshold is fixed. This bounded radius-window statement retains a strict
tolerance gap and the same measured plane. -/
private theorem exists_pos_weakSymmetryEnergy_whole_ball_threshold_of_finrank
    (k l : ℕ) (Λ : ℝ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball (0 : E) 10))
        (P Q : Submodule ℝ E) (x : E) (r : ℝ),
      IsDomainStationary hu →
      Module.finrank ℝ P = k → Module.finrank ℝ Q = l →
      (∫ y in ball (0 : E) 10, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P 0 4 < η →
      (∫ y in ball (0 : E) 10, ‖weakDifferential hu y y‖ ^ 2) < η →
      ‖x‖ ≤ 4 → ‖Pᗮ.starProjection x‖ ≤ η →
      τ ≤ r → r ≤ 4 → weakSymmetryEnergy hu Q x r ≤ ε →
      weakSymmetryEnergy hu Q 0 10 < 3 * ε := by
  classical
  by_contra hbad
  push Not at hbad
  choose ms us hus Ps Qs xs rs hstationary hPdim hQdim henergy hscore hrad
    hxnorm hnormal hrlo hrhi hinner houter using
    fun i : ℕ => hbad (1 / ((i : ℝ) + 1)) (by positivity)
  have hsmall : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hscore0 : Tendsto (fun i => weakSymmetryEnergy (hus i) (Ps i) 0 4)
      atTop (𝓝 0) :=
    squeeze_zero (fun i => weakSymmetryEnergy_nonneg (hus i) (Ps i) 0 4)
      (fun i => (hscore i).le) hsmall
  have hrad0 : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      ‖weakDifferential (hus i) y y‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun i => (hrad i).le) hsmall
  have hnormal0 : Tendsto (fun i => ‖(Ps i)ᗮ.starProjection (xs i)‖)
      atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) hnormal hsmall
  obtain ⟨P, Q, _, _, x, hx, r, hr, μ, νP, νQ, s, hs,
    hP, hQ, hxl, hrl, hμ, hνP, hνQ⟩ :=
    exists_subsequence_wholeWindow_data hus isBounded_ball henergy Ps Qs hPdim hQdim
      xs rs (fun i => by simpa only [mem_closedBall, dist_zero_right] using hxnorm i)
      (fun i => ⟨hrlo i, hrhi i⟩)
  have hrads : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      ‖weakDifferential (hus (s i)) y y‖ ^ 2) atTop (𝓝 0) :=
    hrad0.comp hs.tendsto_atTop
  have hinnerP : Tendsto (fun i => ∫ y in ball (0 : E) 4,
      weakTangentialEnergyDensity (hus (s i)) P y) atTop (𝓝 0) :=
    tendsto_integral_tangential_energy_zero_of_symmetryEnergy_tendsto_zero
      (fun i => hus (s i)) hμ (fun i => Ps (s i)) P hP 0
      (by norm_num : (0 : ℝ) < 4) (ball_subset_ball (by norm_num))
      (hscore0.comp hs.tendsto_atTop)
  have hwholeP : Tendsto (fun i => ∫ y in ball (0 : E) 10,
      weakTangentialEnergyDensity (hus (s i)) P y) atTop (𝓝 0) :=
    tendsto_integral_tangential_energy_zero_of_inner_vanishing
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 10)
      (fun i => hus (s i)) (fun i => hstationary (s i)) hμ P hνP hrads hinnerP
  have hxP : x ∈ P :=
    Submodule.mem_of_tendsto_starProjection_of_normal_norm_tendsto_zero
      (fun i => Ps (s i)) P hP hxl (hnormal0.comp hs.tendsto_atTop)
  have hx4 : ‖x‖ ≤ 4 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hlt := eventually_weakSymmetryEnergy_lt_three_mul_of_inner_bound
    (fun i => hus (s i)) (fun i => hstationary (s i)) hμ Q hνQ
    (fun i => Qs (s i)) hQ P hwholeP hrads hxP hx4
    (fun i => xs (s i)) hxl (fun i => rs (s i)) hrl
    (hτ.trans_le hr.1) (fun i => hrhi (s i)) hε (fun i => hinner (s i))
  obtain ⟨i, hi⟩ := hlt.exists
  exact (not_lt_of_ge (houter (s i))) hi

/-- A single positive threshold works for all background and measured planes
and every finite target dimension. The same measured plane transfers from a
positive-radius inner ball to B10, with tolerance3ε, provided full-source radial
error, inner background-plane score and distance to that plane are small. -/
theorem exists_pos_weakSymmetryEnergy_whole_ball_threshold
    (Λ : ℝ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball (0 : E) 10))
        (P Q : Submodule ℝ E) (x : E) (r : ℝ),
      IsDomainStationary hu →
      (∫ y in ball (0 : E) 10, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P 0 4 < η →
      (∫ y in ball (0 : E) 10, ‖weakDifferential hu y y‖ ^ 2) < η →
      ‖x‖ ≤ 4 → ‖Pᗮ.starProjection x‖ ≤ η →
      τ ≤ r → r ≤ 4 → weakSymmetryEnergy hu Q x r ≤ ε →
      weakSymmetryEnergy hu Q 0 10 < 3 * ε := by
  classical
  choose thresholds hpos hbound using fun ranks : Fin (d + 1) × Fin (d + 1) =>
    exists_pos_weakSymmetryEnergy_whole_ball_threshold_of_finrank
      (d := d) ranks.1.val ranks.2.val Λ hτ hε
  let η := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).inf'
    Finset.univ_nonempty thresholds
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr (fun i _ => hpos i)
  refine ⟨η, hη, ?_⟩
  intro n u hu P Q x r hstationary henergy hscore hrad hx hnormal hrlo hrhi hi
  have hdim (L : Submodule ℝ E) : Module.finrank ℝ L < d + 1 := by
    apply Nat.lt_succ_of_le
    simpa only [finrank_euclideanSpace_fin] using L.finrank_le
  let ranks : Fin (d + 1) × Fin (d + 1) :=
    (⟨Module.finrank ℝ P, hdim P⟩, ⟨Module.finrank ℝ Q, hdim Q⟩)
  have hmin : η ≤ thresholds ranks := Finset.inf'_le thresholds (Finset.mem_univ ranks)
  exact hbound ranks n u hu P Q x r hstationary rfl rfl henergy
    (hscore.trans_le hmin) (hrad.trans_le hmin) hx (hnormal.trans hmin) hrlo hrhi hi


/-- Small score of an actual plane on B4 and small full-source radial error
force a small score of the same plane on B10. The source-plane rank and target
dimension are arbitrary after the positive threshold has been chosen. -/
theorem exists_pos_weakSymmetryEnergy_whole_ball_smallness_threshold
    (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball (0 : E) 10))
        (P : Submodule ℝ E),
      IsDomainStationary hu →
      (∫ y in ball (0 : E) 10, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P 0 4 < η →
      (∫ y in ball (0 : E) 10, ‖weakDifferential hu y y‖ ^ 2) < η →
      weakSymmetryEnergy hu P 0 10 < ε := by
  obtain ⟨η₀, hη₀, htransfer⟩ :=
    exists_pos_weakSymmetryEnergy_whole_ball_threshold (d := d) Λ
      (τ := 4) (ε := ε / 3) (by norm_num) (by positivity)
  refine ⟨min η₀ (ε / 3), lt_min hη₀ (by positivity), ?_⟩
  intro n u hu P hstationary henergy hscore hrad
  have hbackground : weakSymmetryEnergy hu P 0 4 < η₀ :=
    hscore.trans_le (min_le_left _ _)
  have hinner : weakSymmetryEnergy hu P 0 4 ≤ ε / 3 :=
    hscore.le.trans (min_le_right _ _)
  have houter := htransfer n u hu P P (0 : E) 4 hstationary henergy
    hbackground (hrad.trans_le (min_le_left _ _))
    (by simp) (by simpa only [map_zero, norm_zero] using hη₀.le)
    le_rfl le_rfl hinner
  simpa only [show (3 : ℝ) * (ε / 3) = ε by ring] using houter


end DeGiorgi
