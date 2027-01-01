/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialSmooth
import RicciFlow.Geometry.LieGroup.RadialOperatorEstimate
import RicciFlow.Geometry.LieGroup.TrivializedDifferentialComp

/-! # A uniform bound for the actual exponential differential

Apply the actual radial variation estimate to the constant identity form.
Its Maurer--Cartan defect is the actual tangent bracket. This bounds the
left-trivialized differential of the genuine exponential without choosing
an injectivity radius or assuming existence of a logarithm.
-/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The actual exponential differential, trivialized by left translation,
is within exp(norm bracket * norm x)-1 of the identity in operator norm. -/
theorem norm_leftTrivializedDifferential_exp_sub_id_le (x : E) :
    ‖(show E →L[ℝ] E from leftTrivializedDifferential (I := I)
      (J := 𝓘(ℝ, E)) (fun y : E => exp (I := I) (G := G) y) x) -
        ContinuousLinearMap.id ℝ E‖ ≤
      Real.exp (‖tangentBracket (I := I) (G := G)‖ * ‖x‖) - 1 := by
  let γ : ℝ × E → G := fun q => oneParameterCurve (I := I) q.2 q.1
  let theta : E → E →L[ℝ] E := fun _ => ContinuousLinearMap.id ℝ E
  have hswap : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × E => (q.2, q.1)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_snd.prodMk contMDiff_fst
  have hγ : ContMDiff 𝓘(ℝ, ℝ × E) I ∞ γ :=
    (contMDiff_oneParameterCurve_joint (I := I) (G := G)).comp
      (f := fun q : ℝ × E => (q.2, q.1)) hswap
  have hode (q : ℝ × E) (_ : q ∈ (univ : Set (ℝ × E))) :
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, q.2)) q.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := I) (radialVelocity theta q) (γ q))) :=
    isMIntegralCurve_oneParameterCurve (I := I) (G := G) q.2 q.1
  let k := ‖tangentBracket (I := I) (G := G)‖ * ‖x‖
  have hdef (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (v : E) :
      ‖maurerCartanDefect (I := I) (G := G) theta (t • x) v x‖ ≤ k * ‖v‖ := by
    have hb := (tangentBracket (I := I) (G := G)).le_opNorm₂ v x
    simpa only [maurerCartanDefect, theta, fderiv_const_apply,
      zero_apply, zero_sub, sub_zero, zero_add,
      ContinuousLinearMap.id_apply, ← tangentBracket_apply, k, mul_right_comm] using hb
  have he := norm_radialResidualMap_le_gronwallBound (I := I) (P := E) γ hγ (1 : G)
    (fun y => oneParameterCurve_zero (I := I) (G := G) y) theta contDiff_const isOpen_univ hode x
    (fun _ _ => mem_univ _) (norm_nonneg x) (show 0 ≤ k by positivity)
    (fun _ _ => le_rfl) hdef (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hl : HasFDerivAt (fun y : E => ((1 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hchain := leftTrivializedDifferential_comp (I := I)
    (J := 𝓘(ℝ, E)) (J' := 𝓘(ℝ, ℝ × E))
    (f := γ) (h := fun y : E => ((1 : ℝ), y))
    (hγ.mdifferentiableAt (by simp) (x := (1, x))) hl.hasMFDerivAt.mdifferentiableAt
  have hmap : radialResidualMap (I := I) γ theta 1 x =
      (show E →L[ℝ] E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, E))
        (fun y : E => exp (I := I) (G := G) y) x) - ContinuousLinearMap.id ℝ E := by
    rw [hl.hasMFDerivAt.mfderiv] at hchain
    change leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, E))
      (fun y : E => exp (I := I) (G := G) y) x = _ at hchain
    simp only [radialResidualMap, hchain, theta, one_smul]
  rw [hmap] at he
  have hg : gronwallBound 0 k k 1 = Real.exp k - 1 := by
    by_cases hk : k = 0
    · simp only [hk, gronwallBound_K0, zero_mul, zero_add, Real.exp_zero, sub_self]
    · simp only [gronwallBound_of_K_ne_0 hk, zero_mul, zero_add, div_self hk,
        one_mul, mul_one]
  exact he.trans_eq hg

end LieGroup
