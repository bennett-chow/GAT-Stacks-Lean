/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestLaplacian
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

/-! # Energy localization by a scalar cutoff

The first identity is the connection-valued IMS localization formula with one
cutoff. The second bounds multiplication on the first-order graph norm without
using a differential equation for the field.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Multiplication preserves the support condition on every test domain. -/
def dirichletTestMul {Ω : Set M} (χ : C^∞⟮I₄, M; ℝ⟯) (U : dirichletTestFields Ω) :
    dirichletTestFields Ω :=
  ⟨smoothSmul χ χ.contMDiff U.val, by
    obtain ⟨K, hK, hKO, hU⟩ := U.property
    exact ⟨K, hK, hKO, fun x hx => by change χ x • U.val x = 0; rw [hU x hx, smul_zero]⟩⟩

omit [SigmaCompactSpace M] [T3Space M] in
theorem cov_dirichletTestMul {Ω : Set M} (χ : C^∞⟮I₄, M; ℝ⟯) (U : dirichletTestFields Ω)
    (x : M) (v : TangentSpace I₄ x) :
    (LeviCivita g) (dirichletTestMul χ U).val x v =
      χ x • (LeviCivita g) U.val x v + mvfderiv I₄ χ x v • U.val x := by
  have h := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz U.val.mdifferentiableAt
    ((χ.contMDiff x).mdifferentiableAt (by simp))
  exact congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L v) h

omit [SigmaCompactSpace M] [T3Space M] in
theorem cutoff_energy_identity {Ω : Set M} (χ : C^∞⟮I₄, M; ℝ⟯) (U : dirichletTestFields Ω)
    (x : M) :
    vectorDerivativePairing g (dirichletTestMul χ U).val (dirichletTestMul χ U).val x =
      vectorDerivativePairing g U.val (dirichletTestMul (χ * χ) U).val x +
      g.inner x (gradFun g χ x) (gradFun g χ x) * g.inner x (U.val x) (U.val x) := by
  classical
  let b := fun i => smoothOrthoFrame g x i x
  have hd (v : TangentSpace I₄ x) : mvfderiv I₄ (χ*χ : C^∞⟮I₄, M; ℝ⟯) x v =
      2 * χ x * mvfderiv I₄ χ x v := by
    have hχ := ((χ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    change mfderiv I₄ 𝓘(ℝ, ℝ) ((χ : M → ℝ) * (χ : M → ℝ)) x v = _
    rw [(hχ.mul hχ).mfderiv]
    change χ x * mvfderiv I₄ χ x v + χ x * mvfderiv I₄ χ x v = _
    ring
  rw [g_inner_eq_orthonormal_parseval_sum g x (gradFun g χ x) (gradFun g χ x) b
    (smoothOrthoFrame_orthonormal_at_center g x), Finset.sum_mul]
  simp only [vectorDerivativePairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cov_dirichletTestMul, cov_dirichletTestMul, hd]
  rw [inner_gradFun, inner_gradFun_right]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, map_add, add_apply, map_smul, smul_apply,
    smul_eq_mul, g.symm x (U.val x) ((LeviCivita g) U.val x (smoothOrthoFrame g x i x))]
  change _ = _ + (mvfderiv I₄ χ x (b i) * mvfderiv I₄ χ x (b i)) * _
  dsimp only [b]
  ring

omit [SigmaCompactSpace M] [T3Space M] in
theorem cutoff_energy_le {Ω : Set M} (χ : C^∞⟮I₄, M; ℝ⟯) (U : dirichletTestFields Ω)
    (x : M) :
    vectorDerivativePairing g (dirichletTestMul χ U).val (dirichletTestMul χ U).val x ≤
      2 * (χ x * χ x * vectorDerivativePairing g U.val U.val x +
      g.inner x (gradFun g χ x) (gradFun g χ x) * g.inner x (U.val x) (U.val x)) := by
  classical
  let b := fun i => smoothOrthoFrame g x i x
  rw [g_inner_eq_orthonormal_parseval_sum g x (gradFun g χ x) (gradFun g χ x) b
    (smoothOrthoFrame_orthonormal_at_center g x), Finset.sum_mul]
  simp only [vectorDerivativePairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let A := χ x • (LeviCivita g) U.val x (b i)
  let B := mvfderiv I₄ χ x (b i) • U.val x
  have H := metric_inner_self_nonneg g x (A-B)
  have ht : g.inner x (A+B) (A+B) ≤ 2 * (g.inner x A A + g.inner x B B) := by
    simp only [map_add, add_apply, map_sub, sub_apply, g.symm x B A] at H ⊢
    linarith
  rw [inner_gradFun, inner_gradFun_right, cov_dirichletTestMul]
  apply ht.trans_eq
  simp only [A, B, map_smul, smul_apply, smul_eq_mul]
  change _ = 2 * (_ + (mvfderiv I₄ χ x (b i) * mvfderiv I₄ χ x (b i)) * _)
  ring

end BryantBlueprint
