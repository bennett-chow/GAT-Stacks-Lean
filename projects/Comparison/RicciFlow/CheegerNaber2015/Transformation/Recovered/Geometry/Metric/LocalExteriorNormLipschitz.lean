/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientExteriorKatoEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.SqrtEnergyLipschitz
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRegularity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalHarmonicExteriorDistribution

/-! Actual original differential-wedge norms are Lipschitz on compact inner balls. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth original functions on a buffered ball have a differential-wedge norm
that is intrinsically Lipschitz on the closed inner ball. The Lipschitz constant
is constructed. Rank loss, degree zero, and vanishing wedge norm are allowed;
neither harmonicity nor small Hessian energy is assumed. -/
theorem exists_local_intrinsic_lipschitz_exterior_norm
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 3 * r < ρ)
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g o ρ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    ∃ L : ℝ≥0, ∀ x ∈ riemannianClosedBallOf g o r,
      ∀ y ∈ riemannianClosedBallOf g o r,
      edist (q x) (q y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := (3 * r + ρ) / 2
  have hτ : 3 * r < τ := by dsimp only [τ]; linarith
  have hτρ : τ < ρ := by dsimp only [τ]; linarith
  have hrτ : r ≤ τ := by linarith
  let K := riemannianClosedBallOf g o τ
  let U := riemannianBallOf g o ρ
  have hK : IsCompact K := hg.closedEBall_isCompact o τ
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ)).mpr hτρ)
  choose F hF hFu using fun a =>
    exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU (hu a)
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  let qF : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (F a) x)‖
  have hqF0 (x : M) : 0 ≤ qF x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have hqeq (x : M) (hx : x ∈ K) : qF x = q x := by
    dsimp only [qF, q]
    congr 1
    congr 1
    funext a
    exact (hFu a x hx).mfderiv_eq
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => qF x ^ 2) :=
    contMDiffOn_univ.mp (contMDiffOn_norm_exterior_mfderiv_sq g F isOpen_univ
      (fun a => (hF a).contMDiffOn))
  let G (x : M) := ∑ a, normGradSqFun g (F a) x
  let Hs (x : M) := ∑ a, normSq0S g x 2 (hessTensorAt g (F a) x)
  have hGc : Continuous G :=
    continuous_finsetSum _ (fun a _ => (normGradSqFun_contMDiff g (hF a)).continuous)
  have hHc : Continuous Hs := by
    apply continuous_finsetSum
    intro a _
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      (hF a).contMDiffOn (mem_univ x)
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn hGc.continuousOn
  obtain ⟨CH, hCH⟩ := hK.exists_bound_of_continuousOn hHc.continuousOn
  let L := Real.sqrt (max CG 0)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL (x : M) (hx : x ∈ K) (a : Fin k) :
      Real.sqrt (g.inner x (gradFun g (F a) x) (gradFun g (F a) x)) ≤ L := by
    apply Real.sqrt_le_sqrt
    calc
      normGradSqFun g (F a) x ≤ G x :=
        Finset.single_le_sum (fun b _ => normGradSqFun_nonneg g (F b) x) (Finset.mem_univ a)
      _ ≤ ‖G x‖ := le_abs_self _
      _ ≤ CG := hCG x hx
      _ ≤ max CG 0 := le_max_left _ _
  have hH (x : M) (hx : x ∈ K) : Hs x ≤ max CH 0 :=
    (le_abs_self (Hs x)).trans ((hCH x hx).trans (le_max_left _ _))
  let A := L ^ (2 * (k - 1)) * (k : ℝ) * max CH 0
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg _)) (le_max_right _ _)
  let C : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg _⟩
  have hC : (C : ℝ) ^ 2 = A := Real.sq_sqrt hA
  have hgrad (x : M) (hx : x ∈ riemannianBallOf g o τ) :
      normGradSqFun g (fun y => qF y ^ 2) x ≤ 4 * (C : ℝ) ^ 2 * qF x ^ 2 := by
    have hxK : x ∈ K := (show riemannianEDistOf g o x < ENNReal.ofReal τ from hx).le
    have hh := normGradSqFun_exterior_norm_sq_le_hessian_energy g F hF x hL0 (hL x hxK)
    change normGradSqFun g (fun y => qF y ^ 2) x ≤
      4 * (L ^ (2 * (k - 1)) * (k : ℝ) * Hs x) * qF x ^ 2 at hh
    rw [hC]
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hH x hxK)
          (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg _))) (by norm_num)) (sq_nonneg _)
  refine ⟨C, fun x hx y hy => ?_⟩
  have hxK : x ∈ K := hx.trans (ENNReal.ofReal_le_ofReal hrτ)
  have hyK : y ∈ K := hy.trans (ENNReal.ofReal_le_ofReal hrτ)
  have hh := edist_sqrt_energy_le_of_ball_kato_bound g hg o hr hτ he
    (fun x => sq_nonneg (qF x)) hgrad hx hy
  change edist (Real.sqrt (qF x ^ 2)) (Real.sqrt (qF y ^ 2)) ≤
    (C : ℝ≥0∞) * riemannianEDistOf g x y at hh
  rw [Real.sqrt_sq (hqF0 x), Real.sqrt_sq (hqF0 y), hqeq x hxK, hqeq y hyK] at hh
  exact hh
end DifferentialGeometry
