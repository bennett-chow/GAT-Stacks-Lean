/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartVolume
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

import HarmonicMaps.Analysis.Integration.ParametricOpenDensity


/-! # Quantitatively controlled normal charts into the original open source

The chart, its actual Jacobian and its differential bounds are chosen from the
ambient geometry before any Sobolev map. No intrinsic-distance substitution
or extension of a rough map is used.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Retain the ambient normal chart and its corestriction, with all actual
source, inverse-radius, Jacobian and differential bounds on the same chart. -/
theorem exists_uniform_normal_chart_bounds_with_corestriction
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (b : OrthonormalBasis κ ℝ E) (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ A : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      A.source = Metric.ball (0 : E) (2 * ρ) ∧
      A.target = riemannianBallOf g x (2 * ρ) ∧ A.toFun = framedExpMap g x ∧
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Φ.source, (Φ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Φ.source, mfderiv 𝓘(ℝ, E) I Φ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      (∀ q ∈ Φ.target, ‖Φ.symm q‖ = (riemannianEDistOf g x (q : M)).toReal) ∧
      (∀ z ∈ Φ.source,
        (159 / 160 : ℝ) ^ Module.finrank ℝ E ≤
          orthonormalParamDensity (g.restrictOpen U) Φ b z ∧
        orthonormalParamDensity (g.restrictOpen U) Φ b z ≤
          (161 / 160 : ℝ) ^ Module.finrank ℝ E) ∧
      ∀ z ∈ Φ.source,
        let δ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
        δ ≤ 1 / 160 ∧ ∀ w : E,
          (1 - δ) * ‖w‖ ≤ Real.sqrt ((g.restrictOpen U).inner (Φ z)
            (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w)) ∧
          Real.sqrt ((g.restrictOpen U).inner (Φ z)
            (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w)) ≤ (1 + δ) * ‖w‖ := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρsmall : ρ ≤ 1 / 16 := min_le_left _ _
  obtain ⟨ambient, hasrc, hatgt, hamap, hanorm, haJ, _⟩ :=
    exists_uniform_normal_chart_volume g p hK hι hinj hsec b x hx
  have himage : ambient.target ⊆ riemannianBallOf g p 2 := by
    rw [hatgt]
    intro q hq
    calc riemannianEDistOf g p q
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g p x q
      _ < ENNReal.ofReal (3 / 2 : ℝ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hx hq
      _ = ENNReal.ofReal (3 / 2 + 2 * ρ) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have htarget : ambient.target ⊆ (U : Set M) := himage.trans hBU
  have hU : Nonempty U := by
    have h0 : (0 : E) ∈ ambient.source := by
      rw [hasrc]; exact Metric.mem_ball_self (mul_pos (by norm_num) hρ)
    exact ⟨⟨ambient 0, htarget (ambient.map_source' h0)⟩⟩
  obtain ⟨Φ, hsrc', htgt', hval, hinv, hdiff⟩ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.exists_corestrictOpen ambient U hU htarget
  have hsrc : Φ.source = Metric.ball (0 : E) (2 * ρ) := hsrc'.trans hasrc
  have htgt : Φ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) :=
    htgt'.trans (congrArg (fun S => Subtype.val ⁻¹' S) hatgt)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsquare : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hi : InjOn (framedExpMap g x) (Metric.ball (0 : E) (2 * ρ)) := by
    rw [← hamap, ← hasrc]
    exact ambient.injOn
  have hk : ∀ q ∈ riemannianBallOf g x (2 * ρ), ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 := by
    intro q hq
    exact hsec q (himage (hatgt ▸ hq))
  refine ⟨ambient, hasrc, hatgt, hamap, Φ, hsrc, htgt, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hval z (hsrc' ▸ hz)]
    exact congrFun hamap z
  · intro z hz
    rw [hdiff z (hsrc' ▸ hz)]
    change mfderiv 𝓘(ℝ, E) I ambient.toFun z = _
    rw [hamap]
  · intro q hq
    rw [hinv]
    have hq' : q ∈ Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) := htgt ▸ hq
    exact hanorm q hq'
  · intro z hz
    have haz : z ∈ ambient.source := hsrc' ▸ hz
    have heq : (fun y => (Φ y : M)) =ᶠ[𝓝 z] ambient :=
      Filter.eventuallyEq_of_mem (ambient.open_source.mem_nhds haz) hval
    rw [orthonormalParamDensity_restrictOpen,
      orthonormalParamDensity_congr_of_eventuallyEq g b heq]
    exact haJ z haz
  · intro z hz
    have hzball : z ∈ Metric.ball (0 : E) (2 * ρ) := hsrc ▸ hz
    have hzn : ‖z‖ ≤ 2 * ρ :=
      (show ‖z‖ < 2 * ρ from by simpa only [Metric.mem_ball, dist_zero_right] using hzball).le
    have hn := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ 2 * ρ)).mpr hzn) (sq_nonneg K)
    refine ⟨by nlinarith, ?_⟩
    intro w
    have hb := mfderiv_framedExpMap_norm_bounds_of_sectional_bound g x hi
      (show K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 2 from by linarith) hk z hzball w
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
    rw [hdiff z (hsrc' ▸ hz), hval z (hsrc' ▸ hz)]
    change (1 - (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)) * ‖w‖ ≤
        Real.sqrt (g.inner (ambient.toFun z) (mfderiv 𝓘(ℝ, E) I ambient.toFun z w)
          (mfderiv 𝓘(ℝ, E) I ambient.toFun z w)) ∧ _
    rw [hamap]
    exact hb

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The full normal chart into original U retains its exponential map, inverse
radius, density bounds and radius-dependent two-sided differential estimate. -/
theorem exists_uniform_normal_chart_bounds_restrictOpen
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (b : OrthonormalBasis κ ℝ E) (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Φ.source, (Φ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Φ.source, mfderiv 𝓘(ℝ, E) I Φ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      (∀ q ∈ Φ.target, ‖Φ.symm q‖ = (riemannianEDistOf g x (q : M)).toReal) ∧
      (∀ z ∈ Φ.source,
        (159 / 160 : ℝ) ^ Module.finrank ℝ E ≤
          orthonormalParamDensity (g.restrictOpen U) Φ b z ∧
        orthonormalParamDensity (g.restrictOpen U) Φ b z ≤
          (161 / 160 : ℝ) ^ Module.finrank ℝ E) ∧
      ∀ z ∈ Φ.source,
        let δ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
        δ ≤ 1 / 160 ∧ ∀ w : E,
          (1 - δ) * ‖w‖ ≤ Real.sqrt ((g.restrictOpen U).inner (Φ z)
            (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w)) ∧
          Real.sqrt ((g.restrictOpen U).inner (Φ z)
            (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w)) ≤ (1 + δ) * ‖w‖ := by
  obtain ⟨A, _, _, _, Φ, hΦ⟩ :=
    exists_uniform_normal_chart_bounds_with_corestriction g p U hBU hK hι hinj hsec b x hx
  exact ⟨Φ, hΦ⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
