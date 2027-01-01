/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristic

/-! # The literal spatial negative-gradient component in the same physical chart -/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Spatial differentiation uses the literal fixed-time chart, without
changing the point, coordinate, clock or metric. -/
theorem spatial_mvfderiv_toCoveredSpacetime
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ F)
    (p : φ.interiorTimeDomain × φ.Carrier) (v : TangentSpace (𝓡 φ.dim) p.2) :
    mvfderiv (𝓡 φ.dim) (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2 v =
      mvfderiv (coveredSpacetimeModel n) F (φ.toCoveredSpacetime hφ hn p)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
          (φ.toCoveredSpacetime hφ hn) p (0, v)) := by
  let inc : φ.Carrier → φ.interiorTimeDomain × φ.Carrier := fun y => (p.1, y)
  have hi : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ inc :=
    contMDiff_const.prodMk contMDiff_id
  have hΦ := φ.contMDiff_toCoveredSpacetime hc hφ hn
  change mvfderiv (𝓡 φ.dim) (F ∘ (φ.toCoveredSpacetime hφ hn ∘ inc)) p.2 v = _
  rw [mvfderiv_comp_apply p.2 (hF.mdifferentiableAt (by simp))
    ((hΦ.comp hi).mdifferentiableAt (by simp))]
  rw [mfderiv_comp p.2 (hΦ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
  have hd : mfderiv (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) inc p.2 v = (0, v) := by
    rw [show inc = (fun y => ((fun _ : φ.Carrier => p.1) y, id y)) from rfl,
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    rfl
  simp only [ContinuousLinearMap.comp_apply, hd, inc, Function.comp_apply, Prod.eta]

variable [IsManifold (coveredSpacetimeModel n) ∞ (CoveredSpacetime A n)]

set_option backward.isDefEq.respectTransparency false in
/-- The full canonical gradient splits into its physical time derivative and
the gradient in the original time-dependent spatial metric. -/
theorem gradientFun_eq_product_pushforward
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (hG : CoveredSpacetime.HasTimeProductMetric G)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ F)
    (p : φ.interiorTimeDomain × φ.Carrier) :
    gradientFun G F (φ.toCoveredSpacetime hφ hn p) =
      mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p
        (mvfderiv (coveredSpacetimeModel n) F (φ.toCoveredSpacetime hφ hn p)
          (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
            (φ.toCoveredSpacetime hφ hn) p (1, 0)),
         gradientFun (φ.metric (p.1 : ℝ))
           (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2) := by
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  have hl := (φ.coveredPartialDiffeomorph hc hφ hn).isLocalDiffeomorphAt
    ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞ (mem_univ p)
  change IsLocalDiffeomorphAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞
    (φ.toCoveredSpacetime hφ hn) p at hl
  let D := mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
    (φ.toCoveredSpacetime hφ hn) p
  let dF := mvfderiv (coveredSpacetimeModel n) F (φ.toCoveredSpacetime hφ hn p)
  let L := hl.mfderivToContinuousLinearEquiv (by simp)
  apply gradientFun_eq_of_flat
  ext V
  obtain ⟨v, rfl⟩ := L.surjective V
  let B := gradientFun (φ.metric (p.1 : ℝ))
    (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2
  change dF (D v) = G.inner (φ.toCoveredSpacetime hφ hn p)
    (D (dF (D (1, 0)), B)) (D v)
  have hB : (φ.metric (p.1 : ℝ)).inner p.2 B v.2 = dF (D (0, v.2)) :=
    (inner_gradientFun (φ.metric (p.1 : ℝ))
      (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2 v.2).trans
      (spatial_mvfderiv_toCoveredSpacetime hc φ hφ hn hF p v.2)
  have hm := hG φ hφ hn p (dF (D (1, 0)), B) v
  change G.inner (φ.toCoveredSpacetime hφ hn p) (D (dF (D (1, 0)), B)) (D v) =
    dF (D (1, 0)) * v.1 + (φ.metric (p.1 : ℝ)).inner p.2 B v.2 at hm
  rw [hB] at hm
  have hv : v = v.1 • (1, 0) + (0, v.2) := by
    apply Prod.ext
    · change v.1 = v.1 * 1 + 0
      ring
    · change v.2 = v.1 • (0 : EuclideanSpace ℝ (Fin φ.dim)) + v.2
      simp
  have hs := congrArg (fun u => dF (D u)) hv
  rw [D.map_add (v.1 • (1, 0)) (0, v.2), D.map_smul v.1 (1, 0),
    dF.map_add (v.1 • D (1, 0)) (D (0, v.2)), dF.map_smul v.1 (D (1, 0))] at hs
  change dF (D v) = v.1 * dF (D (1, 0)) + dF (D (0, v.2)) at hs
  calc
    dF (D v) = dF (D (1, 0)) * v.1 + dF (D (0, v.2)) := by
      simpa only [mul_comm] using hs
    _ = _ := hm.symm

set_option backward.isDefEq.respectTransparency false in
/-- The same canonical characteristic is exactly the native (1, -grad_{g_t} F)
field in every actual product chart. -/
theorem clockGradientSuspension_eq_spatial_pushforward
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (G : SmoothRiemannianMetric (coveredSpacetimeModel n) (CoveredSpacetime A n))
    (hG : CoveredSpacetime.HasTimeProductMetric G)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ F)
    (p : φ.interiorTimeDomain × φ.Carrier) :
    clockGradientSuspension G CoveredSpacetime.clock F (φ.toCoveredSpacetime hφ hn p) =
      mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p
        (1, -gradientFun (φ.metric (p.1 : ℝ))
          (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2) := by
  let z := φ.toCoveredSpacetime hφ hn p
  let D := mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
    (φ.toCoveredSpacetime hφ hn) p
  let B := gradientFun (φ.metric (p.1 : ℝ))
    (fun y => F (φ.toCoveredSpacetime hφ hn (p.1, y))) p.2
  let a := mvfderiv (coveredSpacetimeModel n) F z (D (1, 0))
  have hT := gradientFun_clock_eq_time_pushforward_of_product_metric hc φ hφ hn G p
    (hG φ hφ hn p)
  have hV := gradientFun_eq_product_pushforward hc G hG φ hφ hn hF p
  change gradientFun G CoveredSpacetime.clock z = D (1, 0) at hT
  change gradientFun G F z = D (a, B) at hV
  have hC : mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock z (D (a, B)) = a := by
    exact clock_derivative_toCoveredSpacetime hc φ hφ hn p (a, B)
  change (1 + mvfderiv (coveredSpacetimeModel n) CoveredSpacetime.clock z
    (gradientFun G F z)) • gradientFun G CoveredSpacetime.clock z - gradientFun G F z =
    D (1, -B)
  rw [hV, hT, hC]
  let e : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p := (1, 0)
  let b : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p := (a, B)
  let c : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p := (1, -B)
  change (1 + a) • D e - D b = D c
  have hp : (1 + a) • e - b = c := by
    apply Prod.ext
    · change (1 + a) * 1 - a = 1
      ring
    · change (1 + a) • (0 : EuclideanSpace ℝ (Fin φ.dim)) - b.2 = -b.2
      simp
  calc
    (1 + a) • D e - D b = D ((1 + a) • e - b) := by
      rw [D.map_sub ((1 + a) • e) b, D.map_smul (1 + a) e]
    _ = D c := congrArg D hp
end RicciFlow.Geometry.SpacetimeChart
