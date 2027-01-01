/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedLevelConnection

/-! # Ambient numerator for all intrinsic curvature derivatives of a potential level -/

noncomputable section
open Set Filter Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace BryantBlueprint.SphericalEnd
open NormalEndChart
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace L] [ChartedSpace (Euc 3) L] [IsManifold I₃ ∞ L] [T3Space L]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {h : SmoothRiemannianMetric I₃ L} {F : L → M}
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

private def cross₁ : Fin 4 ≃ Fin 4 := (Equiv.swap 2 3).trans (Equiv.swap 1 3)
private def cross₂ : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

/-- The numerator of Gauss's equation at Hamilton energy E, before dividing
by the squared length of the normal gradient. -/
def levelGaussNumerator (g : SmoothRiemannianMetric I₄ M) (E : ℝ) : Field 4 :=
  let R := metricRm04 g
  let B := tensor0SFieldProduct ∞ (metricRicci g) (metricRicci g)
  E • R - tensor0SFieldProduct ∞ (scalarCurvatureTensor g) R +
    Tensor0SField.domDomCongr ∞ cross₁ B - Tensor0SField.domDomCongr ∞ cross₂ B

private theorem ricci_slots (p : M) (v : Fin 2 → TangentSpace I₄ p) :
    metricRicci g p v = ricciTensor g p (v 0) (v 1) := by
  have he : v = vec2 (I := I₄) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  exact (congrArg (metricRicci g p) he).trans (metricRicciAt_apply_eq_ricciTensor ..)

theorem levelGaussNumerator_apply (E : ℝ) (p : M) (v : Fin 4 → TangentSpace I₄ p) :
    levelGaussNumerator g E p v = (E-metricScalarAt g p)*metricRm04 g p v +
      ricciTensor g p (v 0) (v 3) * ricciTensor g p (v 1) (v 2) -
      ricciTensor g p (v 0) (v 2) * ricciTensor g p (v 1) (v 3) := by
  let B := tensor0SFieldProduct ∞ (metricRicci g) (metricRicci g)
  change E * metricRm04 g p v -
    tensor0SFieldProduct ∞ (scalarCurvatureTensor g) (metricRm04 g) p v +
    Tensor0SField.domDomCongr ∞ cross₁ B p v - Tensor0SField.domDomCongr ∞ cross₂ B p v = _
  have hB (u : Fin 4 → TangentSpace I₄ p) : B p u =
      ricciTensor g p (u 0) (u 1) * ricciTensor g p (u 2) (u 3) := by
    unfold B
    rw [tensor0SField_product_apply, ricci_slots, ricci_slots]
    rfl
  simp only [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply, scalarCurvatureTensor_apply, hB]
  have he : v ∘ Fin.natAdd 0 = v := by funext i; exact congrArg v (Fin.ext (Nat.zero_add _))
  rw [he]
  have h₁ : (cross₁ 0, cross₁ 1, cross₁ 2, cross₁ 3) = (0, 3, 1, 2) := by decide
  have h₂ : (cross₂ 0, cross₂ 1, cross₂ 2, cross₂ 3) = (0, 2, 1, 3) := by decide
  simp only [Prod.mk.injEq] at h₁ h₂
  change E * _ - _ * _ +
    ricciTensor g p (v (cross₁ 0)) (v (cross₁ 1)) *
      ricciTensor g p (v (cross₁ 2)) (v (cross₁ 3)) -
    ricciTensor g p (v (cross₂ 0)) (v (cross₂ 1)) *
      ricciTensor g p (v (cross₂ 2)) (v (cross₂ 3)) = _
  rw [h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2, h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
  ring

private theorem rm_slots {e : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc e) N]
    [IsManifold (𝓡 e) ∞ N] [T2Space N] (m : SmoothRiemannianMetric (𝓡 e) N) (p : N)
    (v : Fin 4 → TangentSpace (𝓡 e) p) :
    metricRm04 m p v = metricRm04StandardAt m p (v 0) (v 1) (v 2) (v 3) := by
  change metricRm04At m p v = metricRm04At m p (vec4 (I := 𝓡 e) (v 0) (v 1) (v 2) (v 3))
  exact congrArg (metricRm04At m p) (by funext i; fin_cases i <;> rfl)

/-- Repeated intrinsic covariant derivatives of the curvature tensor have smooth
ambient numerators on the original soliton, including its critical set. -/
def levelCurvatureNumerator (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) (E : ℝ) :
    (j : ℕ) → Field (4+j)
  | 0 => levelGaussNumerator g E
  | j+1 => levelCovNumerator g f E (j+1) (levelCurvatureNumerator g f E j)

theorem IsPotentialLevelImmersion.curvature_identity (H : IsPotentialLevelImmersion g f h F)
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (he : ∀ p, hamiltonEnergy g f p = E)
    (hr : ∀ q, metricScalarAt g (F q) < E) (j : ℕ)
    (q : L) (v : Fin (4 + j) → TangentSpace I₃ q) :
    (E-metricScalarAt g (F q)) ^ (j+1) * iterCov h 4 (metricRm04 h) j q v =
      levelCurvatureNumerator g f E j (F q) (fun i => mfderiv I₃ I₄ F q (v i)) := by
  induction j generalizing q with
  | zero =>
    let D := mfderiv I₃ I₄ F q
    let G := gradFun g f (F q)
    let w := E - metricScalarAt g (F q)
    have hw : 0 < w := sub_pos.mpr (hr q)
    have hG : g.inner (F q) G G = w := by
      have hc := he (F q)
      change metricScalarAt g (F q) + g.inner (F q) G G = E at hc
      dsimp [w]
      linarith only [hc]
    have hshape (X Y : TangentSpace I₃ q) :
        secondFundamentalFormAmbientAt h g F q X Y =
          (-ricciTensor g (F q) (D X) (D Y) / w) • G := by
      rw [H.secondFundamental_eq q X Y (hG.trans_gt hw),
        ← hessFun_eq_abstract g f.contMDiff, hessian_outward_potential g f hs, hG]
    have hGauss := gauss_equation_of_inner_map H.smooth
      (fun z X Y => (H.inner z X Y).symm) q (v 0) (v 1) (v 2) (v 3)
    change w^1 * metricRm04 h q v = levelGaussNumerator g E (F q) _
    rw [pow_one, levelGaussNumerator_apply, rm_slots h, rm_slots g, hGauss]
    simp only [hshape, map_smul, smul_apply, smul_eq_mul, hG]
    change w * (_ + _ - _) = w * _ + _ - _
    field_simp [hw.ne']
    ring
  | succ j ih =>
    have hi : Fin.cons (mfderiv I₃ I₄ F q (v 0))
        (fun i => mfderiv I₃ I₄ F q (Fin.tail v i)) =
        (fun i => mfderiv I₃ I₄ F q (v i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have heq := H.weighted_covStep hs he hr j _ _ ih q (v 0) (Fin.tail v)
    dsimp only at heq
    rw [Fin.cons_self_tail] at heq
    exact heq.trans (congrArg (levelCovNumerator g f E (j+1)
      (levelCurvatureNumerator g f E j) (F q)) hi)

end BryantBlueprint.SphericalEnd
