/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import Mathlib.Analysis.Real.Pi.Bounds
import HarmonicMaps.Geometry.Riemannian.NormalLogarithm

/-! # The common logarithm under the original uniform geometric hypotheses

The explicit radius precedes the map or finite family. No completeness or
positive-dimensional assumption is used. Source: Chapter4, V184.
-/
noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original sectional/injectivity bounds supply one full raw diagonal
inverse at the explicit radius `4 * rho`, simultaneously for all interior
centers. Its target and vector lengths use the original metric. -/
theorem exists_log_family_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ q ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g q)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧
      (∀ q ∈ riemannianBallOf g p (3 / 2),
        riemannianBallOf g q (4 * ρ) ⊆ riemannianBallOf g p 2) ∧
      ∃ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
        (L : (x : M) → M → TangentSpace I x),
        Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
          Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} ∧
        Φ.target = {b | b.1 ∈ riemannianBallOf g p (3 / 2) ∧
          riemannianEDistOf g b.1 b.2 < ENNReal.ofReal (4 * ρ)} ∧
        Φ.toFun = (fun v => (v.proj, expMap (I := I) g v.proj v.snd)) ∧
        ContMDiffOn (I.prod I) I.tangent ∞
          (fun b : M × M => (⟨b.1, L b.1 b.2⟩ : TangentBundle I M)) Φ.target ∧
        (∀ b ∈ Φ.target, (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) ∧
        (∀ b ∈ Φ.target, b.2 ∈ riemannianBallOf g p 2 ∧
          L b.1 b.2 ∈ expDomain g b.1 ∧ expMap g b.1 (L b.1 b.2) = b.2 ∧
          Real.sqrt (g.inner b.1 (L b.1 b.2) (L b.1 b.2)) =
            (riemannianEDistOf g b.1 b.2).toReal) ∧
        (∀ (q : M) (v : TangentSpace I q), q ∈ riemannianBallOf g p (3 / 2) →
          Real.sqrt (g.inner q v v) < 4 * ρ → L q (expMap g q v) = v) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h4ι : 4 * ρ < ι := by linarith
  have h4K : K * (4 * ρ) ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (4 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 4 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr h4K
    nlinarith [Real.pi_gt_three]
  have hcontain (q : M) (hq : q ∈ riemannianBallOf g p (3 / 2)) :
      riemannianBallOf g q (4 * ρ) ⊆ riemannianBallOf g p 2 := by
    intro z hz
    calc riemannianEDistOf g p z
        ≤ riemannianEDistOf g p q + riemannianEDistOf g q z :=
          riemannianEDistOf_triangle g p q z
      _ < ENNReal.ofReal (3 / 2 : ℝ) + ENNReal.ofReal (4 * ρ) :=
        ENNReal.add_lt_add hq hz
      _ = ENNReal.ofReal (3 / 2 + 4 * ρ) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hi (q : M) (hq : q ∈ riemannianBallOf g p (3 / 2)) :
      InjOn (framedExpMap g q) (Metric.ball (0 : E) (4 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g q
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr h4ι).trans_le (hinj q hq))
  have hl (q : M) (hq : q ∈ riemannianBallOf g p (3 / 2)) :
      IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (framedExpMap g q) (Metric.ball (0 : E) (4 * ρ)) :=
    isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g q (hi q hq) hsmall
      (fun z hz => hsec z (hcontain q hq hz))
  have hU : IsOpen (riemannianBallOf g p (3 / 2)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
      continuous_const
  have hne : (riemannianBallOf g p (3 / 2)).Nonempty := by
    refine ⟨p, ?_⟩
    change riemannianEDistOf g p p < ENNReal.ofReal (3 / 2 : ℝ)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨Φ, L, hsrc, htgt, hΦ, hsmooth, htotal, hInv, hleft⟩ :=
    exists_log_family_on_normal_window
      (U := riemannianBallOf g p (3 / 2)) (R := 4 * ρ)
      g hU hne (by positivity) hi hl
  refine ⟨hρ, hρ1, hcontain, Φ, L, hsrc, htgt, hΦ, hsmooth, htotal, ?_, hleft⟩
  intro b hb
  have hshort : b.1 ∈ riemannianBallOf g p (3 / 2) ∧
      riemannianEDistOf g b.1 b.2 < ENNReal.ofReal (4 * ρ) := by
    simpa only [htgt, Set.mem_ofPred_eq] using hb
  exact ⟨hcontain b.1 hshort.1 hshort.2, hInv b hb⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
