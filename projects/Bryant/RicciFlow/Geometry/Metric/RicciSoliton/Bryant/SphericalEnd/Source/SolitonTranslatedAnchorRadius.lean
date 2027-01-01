/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCurvatureRadius
import RicciFlow.Geometry.Flow.RicciFlow.MetricLocalityLocal
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm

/-! # Uniform original curvature radius from an anchored spatial comparison -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Curvature
open RicciFlow.Geometry.LocalBarrier
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SteadyTranslation
variable {E F H H' P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [T2Space P] [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

/-- The reference slice can move with the stage. A lower metric comparison there
and a zeroth-curvature bound along its fixed labels through the time window give
one positive true ambient curvature radius everywhere in the buffered product.
The stage threshold may depend on the translated product point. -/
theorem uniform_original_radius_of_anchor_tests
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := J) (M := M) (D n))
    (g : SmoothRiemannianMetric I P) (φ : ℕ → PartialDiffeomorph I J P M ∞)
    (t₀ : ℕ → ℝ) {a b τ ρ L C : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hflow : ∀ᶠ n in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn (S n).base.metric (Icc a b))
    (ht₀ : ∀ᶠ n in atTop, t₀ n ∈ Icc a b)
    (hc : ∀ p, IsCompact (riemannianClosedBallOf g p ρ))
    (hstage : ∀ p, ∀ᶠ n in atTop, riemannianClosedBallOf g p ρ ⊆ (φ n).source ∧
      (∀ z ∈ riemannianClosedBallOf g p ρ, ∀ v : TangentSpace I z,
        let w := mfderiv I J (φ n) z v
        g.inner z v v ≤ L ^ 2 * ((S n).base.metric (t₀ n)).inner (φ n z) w w) ∧
      ∀ z ∈ riemannianClosedBallOf g p ρ, ∀ s ∈ Icc a b,
        curvDerivNorm 0 ((S n).base.metric s) (φ n z) ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, ∀ᶠ n in atTop, ∀ t ∈ Icc (a + τ) (b - τ),
      ENNReal.ofReal r ≤ curvatureRadius (S n) (φ n p) t := by
  let K := (Module.finrank ℝ F : ℝ) * C
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC
  let A := Real.exp (2*K*(b-a))
  have hA : 0 < A := Real.exp_pos _
  let L' := L * Real.sqrt A
  have hL' : 0 < L' := mul_pos hL (Real.sqrt_pos.mpr hA)
  apply uniform_original_radius_of_translated_curvature S (fun _ => g) φ _ (C := C) hρ hτ hL'
    (fun _ _ p => hc p)
  intro p
  filter_upwards [hstage p,hflow,ht₀] with n hn hF h₀
  intro t ht
  have hmem : t ∈ Icc a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨hn.1,?_,?_⟩
  · intro z hz v
    let x := φ n z
    let w := mfderiv I J (φ n) z v
    let G := (S n).base.metric
    have hRic (s : ℝ) (hs : s ∈ Icc a b) (y : M) (hy : y ∈ ({x} : Set M))
        (V : TangentSpace J y) : |ricciTensor (G s) y V V| ≤ K * (G s).inner y V V := by
      have hyx : y = x := hy
      subst y
      have hR := hn.2.2 z hz s hs
      have hh := abs_ricciTensor_le_pred_mul_rmNorm (G s) x V
      rw [← curvDerivNorm_zero_eq_sqrt_normSq] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg ..)
      exact (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
    have hcmp := metric_inner_le_exp_of_local_ricci G hF.equation hRic h₀ hmem
      (mem_singleton x) w
    have hd : |t₀ n-t| ≤ b-a := abs_le.mpr ⟨by linarith [h₀.1,hmem.2],by linarith [h₀.2,hmem.1]⟩
    have he : Real.exp (2*K*|t₀ n-t|) ≤ A := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hK))
    have hcmp' := hcmp.trans (mul_le_mul_of_nonneg_right he (metric_inner_self_nonneg ..))
    exact (hn.2.1 z hz v).trans ((mul_le_mul_of_nonneg_left hcmp' (sq_nonneg L)).trans_eq (by
      dsimp only [L']
      rw [mul_pow,Real.sq_sqrt hA.le,mul_assoc]))
  · intro s _ hst z hz
    have hs : s ∈ Icc a b := ⟨by linarith [ht.1,(abs_le.mp hst).1],
      by linarith [ht.2,(abs_le.mp hst).2]⟩
    exact hn.2.2 z hz s hs

end BryantBlueprint.SteadyTranslation
