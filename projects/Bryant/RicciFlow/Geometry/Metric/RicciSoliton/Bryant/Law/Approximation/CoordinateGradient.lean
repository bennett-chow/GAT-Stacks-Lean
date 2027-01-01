/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ModelCovariantJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.InverseGram

/-! # The intrinsic first derivative from a bilinear coordinate model -/

noncomputable section
open Manifold Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Two" => Tensor0SField (I := I₄) (M := Cart) ∞ 2

private theorem threeSlots_le (D : Cart →L[ℝ] CartesianBilinear) (u v w : Cart) :
    ‖D u v w‖ ≤ ‖D‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  apply ((D u).le_opNorm₂ v w).trans
  gcongr
  exact D.le_opNorm u

private theorem twoSlots_bound (B : CartesianBilinear) {v w : Cart} {a b : ℝ}
    (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ b) : ‖B v w‖ ≤ ‖B‖*a*b :=
  (B.le_opNorm₂ v w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    hw (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hv)))

/-- A coercivity constant and the first metric jet bound every Christoffel bilinear map. -/
theorem coordinateConnection_norm_le (G : Cart → CartesianBilinear) (x u v : Cart)
    {J : ℝ} (hJ : 0 ≤ J) (h : ∀ w : Cart, ‖w‖^2 ≤ J*G x w w) :
    ‖coordinateConnection G u v x‖ ≤ J * (3/2 * ‖fderiv ℝ G x‖ * ‖u‖ * ‖v‖) := by
  let D := fderiv ℝ G x
  have hk := MetricKoszul.koszul_cov_norm_le D (norm_nonneg D) (threeSlots_le D) u v
  unfold coordinateConnection
  rw [koszulPair_apply]
  exact ((G x).inverse.le_opNorm _).trans (mul_le_mul (norm_inverseGram_le _ hJ h) hk
    (norm_nonneg _) hJ)

/-- Explicit expression for the covariant derivative of a two-tensor in an arbitrary smooth
Euclidean metric germ, with all three slots allowed to vary independently. -/
theorem modelCovComponent_one_eq (g : Metric₄) (A : Two) (x : Cart) (H : Cart → CartesianBilinear)
    (hH : ContDiffAt ℝ ∞ H x)
    (he : ∀ᶠ z in 𝓝 x, ∀ v w : Cart, A z (vec2 (I := I₄) v w) = H z v w) (u v w : Cart) :
    iterCov g 2 A 1 x (vec3 (I := I₄) u v w) =
      fderiv ℝ H x u v w - H x (coordinateConnection (euclideanGram g) u v x) w -
        H x v (coordinateConnection (euclideanGram g) u w x) := by
  have hd := fderiv_modelCovComponent g A 0 (vec2 (I := I₄) (x := x) v w) x u
  have hh : modelCovComponent g A 0 (vec2 (I := I₄) (x := x) v w) =ᶠ[𝓝 x]
      fun z => H z v w := he.mono fun z hz => hz v w
  have htest := (hH.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have ht := (htest.clm_apply (hasFDerivAt_const w x)).fderiv
  rw [hh.fderiv_eq,ht,Fin.sum_univ_two] at hd
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
    map_zero,zero_add] at hd
  let Γ := fun a => coordinateConnection (euclideanGram g) u a x
  have h₀ : Function.update (vec2 (I := I₄) (x := x) v w) 0 (Γ v) = vec2 (I := I₄) (Γ v) w :=
    funext fun i => by fin_cases i <;> rfl
  have h₁ : Function.update (vec2 (I := I₄) (x := x) v w) 1 (Γ w) = vec2 (I := I₄) v (Γ w) :=
    funext fun i => by fin_cases i <;> rfl
  have h₂ : Fin.cons u (vec2 (I := I₄) (x := x) v w) = vec3 (I := I₄) u v w :=
    funext fun i => by fin_cases i <;> rfl
  change _ = iterCov g 2 A 1 x (Fin.cons u (vec2 (I := I₄) v w)) +
    (A x (Function.update (vec2 (I := I₄) v w) 0 (Γ v)) +
      A x (Function.update (vec2 (I := I₄) v w) 1 (Γ w))) at hd
  rw [h₀,h₁,h₂,he.self_of_nhds,he.self_of_nhds] at hd
  linarith only [hd]

set_option maxHeartbeats 800000 in
-- Evaluating the chart germ on the metric orthonormal basis unfolds model tangent slots.
/-- A dimension-four conversion of a first ordinary jet bound to the Hilbert--Schmidt
norm of the covariant derivative. Both order-zero and order-one terms are retained. -/
theorem sqrt_normSq_covOne_of_coordinate (g : Metric₄) (A : Two) (x : Cart)
    (H : Cart → CartesianBilinear) (hH : ContDiffAt ℝ ∞ H x)
    (he : ∀ᶠ z in 𝓝 x, ∀ v w : Cart, A z (vec2 (I := I₄) v w) = H z v w)
    {J : ℝ} (hJ : 0 ≤ J) (hg : ∀ u : Cart, ‖u‖^2 ≤ J * euclideanGram g x u u) :
    √(normSq0S g x 3 (iterCov g 2 A 1 x)) ≤
      8 * (√J)^3 * (‖fderiv ℝ H x‖ + 3*J*‖fderiv ℝ (euclideanGram g) x‖*‖H x‖) := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have hnorm (i) : ‖b i‖ ≤ √J := by
    have h := hg (b i)
    have hunit : euclideanGram g x (b i) (b i) = 1 := by
      change g.inner x (b i) (b i) = 1
      simpa using hb i i
    rw [hunit,mul_one] at h
    exact (Real.le_sqrt (norm_nonneg _) hJ).mpr h
  let Γ (u v) := coordinateConnection (euclideanGram g) u v x
  let DG := ‖fderiv ℝ (euclideanGram g) x‖
  let DH := ‖fderiv ℝ H x‖
  let B := (√J)^3 * (DH + 3*J*DG*‖H x‖)
  have hconn (i j) : ‖Γ (b i) (b j)‖ ≤ J*(3/2*DG*√J*√J) := by
    apply (coordinateConnection_norm_le _ _ _ _ hJ hg).trans
    dsimp only [DG]
    gcongr <;> first | exact hnorm _ | exact norm_nonneg _
  have ht (i j k) : |iterCov g 2 A 1 x (vec3 (I := I₄) (b i) (b j) (b k))| ≤ B := by
    rw [modelCovComponent_one_eq g A x H hH he (b i) (b j) (b k)]
    rw [← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    have h₁ : ‖fderiv ℝ H x (b i) (b j) (b k)‖ ≤ DH*√J*√J*√J :=
      (threeSlots_le _ _ _ _).trans (by
        dsimp only [DH]; gcongr <;> first | exact hnorm _ | exact norm_nonneg _)
    have h₂ := twoSlots_bound (H x) (hconn i j) (hnorm k)
    have h₃ := twoSlots_bound (H x) (hnorm j) (hconn i k)
    change _ + _ + _ ≤ B
    apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
    dsimp only [B]; ring
  have h := sqrt_normSq0S_le_card_of_component_bound g x 3 b
    (metricInverseInBasis_of_orthonormal g b hb) (iterCov g 2 A 1 x) B
    (by dsimp [B,DG,DH]; positivity) (fun s => ?_)
  · have hcard : Fintype.card (Fin 3 → Fin (Module.finrank ℝ (TangentSpace I₄ x))) = 64 := by
      change Fintype.card (Fin 3 → Fin (Module.finrank ℝ Cart)) = 64
      norm_num [Fintype.card_fun,Cart,Euc]
    rw [hcard] at h
    rw [Nat.cast_ofNat,show Real.sqrt (64:ℝ) = 8 by norm_num] at h
    exact h.trans_eq (by dsimp only [B,DG,DH]; ring)
  · rw [component0S_apply]
    have hs : (fun j : Fin 3 => b (s j)) = vec3 (I := I₄) (b (s 0)) (b (s 1)) (b (s 2)) :=
      funext fun j => by fin_cases j <;> rfl
    rw [hs]
    exact ht _ _ _

end BryantLaw
