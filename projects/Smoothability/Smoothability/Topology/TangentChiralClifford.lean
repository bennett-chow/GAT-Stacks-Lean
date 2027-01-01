/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentChiralSymbol
public import Smoothability.Topology.TangentSymbolAlgebra

/-! # The original chiral negative Clifford action and its actual inverse -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- Negative Clifford multiplication on the ORIGINAL positive chiral fibre. -/
@[expose] def positiveTangentClifford (x : M) (v : TangentSpace I x) :
    (s.chiralSpinorCore 1).Fiber x →ₗ[ℂ] (s.chiralSpinorCore (-1)).Fiber x :=
  (-Complex.I) • s.positiveTangentSymbol x v

/-- Negative Clifford multiplication on the ORIGINAL negative chiral fibre. -/
@[expose] def negativeTangentClifford (x : M) (v : TangentSpace I x) :
    (s.chiralSpinorCore (-1)).Fiber x →ₗ[ℂ] (s.chiralSpinorCore 1).Fiber x :=
  (-Complex.I) • s.negativeTangentSymbol x v

/-- Inclusion of the positive restriction is exactly the full original negative action. -/
theorem positiveTangentClifford_inclusion (x : M) (v : TangentSpace I x)
    (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.chiralSpinorInclusion (-1) ⟨x, s.positiveTangentClifford x v ψ⟩ =
      (⟨x, s.tangentCliffordFiber x v
        (s.chiralSpinorInclusion 1 ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) := rfl

/-- The opposite ORIGINAL restriction composes to minus the ORIGINAL tangent metric. -/
theorem negative_positiveTangentClifford (x : M) (v : TangentSpace I x)
    (ψ : (s.chiralSpinorCore 1).Fiber x) :
    s.negativeTangentClifford x v (s.positiveTangentClifford x v ψ) =
      -(s.metric.inner x v v : ℂ) • ψ := by
  apply Subtype.ext
  exact s.tangentCliffordFiber_sq x v (s.chiralSpinorInclusion 1 ⟨x, ψ⟩).2

/-- Inclusion of the negative restriction is exactly the full original negative action. -/
theorem negativeTangentClifford_inclusion (x : M) (v : TangentSpace I x)
    (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.chiralSpinorInclusion 1 ⟨x, s.negativeTangentClifford x v ψ⟩ =
      (⟨x, s.tangentCliffordFiber x v
        (s.chiralSpinorInclusion (-1) ⟨x, ψ⟩).2⟩ : s.spinorCore.TotalSpace) := rfl

/-- The opposite ORIGINAL restriction composes to minus the ORIGINAL tangent metric. -/
theorem positive_negativeTangentClifford (x : M) (v : TangentSpace I x)
    (ψ : (s.chiralSpinorCore (-1)).Fiber x) :
    s.positiveTangentClifford x v (s.negativeTangentClifford x v ψ) =
      -(s.metric.inner x v v : ℂ) • ψ := by
  apply Subtype.ext
  exact s.tangentCliffordFiber_sq x v (s.chiralSpinorInclusion (-1) ⟨x, ψ⟩).2

private theorem metric_complex_ne_zero (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    -(s.metric.inner x v v : ℂ) ≠ 0 := by
  apply neg_ne_zero.mpr
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.zero_re] at hr
  exact (ne_of_gt (s.metric.pos x v hv)) hr

/-- Every NONZERO actual tangent vector gives an invertible map between the original
chiral fibres. Its inverse is the opposite action scaled by the original metric square. -/
theorem positiveTangentClifford_bijective (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    Function.Bijective (s.positiveTangentClifford x v) := by
  let a : ℂ := -(s.metric.inner x v v : ℂ)
  have ha : a ≠ 0 := s.metric_complex_ne_zero x v hv
  let R : (s.chiralSpinorCore (-1)).Fiber x → (s.chiralSpinorCore 1).Fiber x :=
    fun ψ => a⁻¹ • s.negativeTangentClifford x v ψ
  have hleft : Function.LeftInverse R (s.positiveTangentClifford x v) := by
    intro ψ
    change a⁻¹ • s.negativeTangentClifford x v (s.positiveTangentClifford x v ψ) = ψ
    rw [s.negative_positiveTangentClifford]
    change a⁻¹ • (a • ψ) = ψ
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hright : Function.RightInverse R (s.positiveTangentClifford x v) := by
    intro ψ
    change s.positiveTangentClifford x v (a⁻¹ • s.negativeTangentClifford x v ψ) = ψ
    rw [map_smul, s.positive_negativeTangentClifford]
    change a⁻¹ • (a • ψ) = ψ
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Every NONZERO actual tangent vector gives an invertible map between the original
chiral fibres. Its inverse is the opposite action scaled by the original metric square. -/
theorem negativeTangentClifford_bijective (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    Function.Bijective (s.negativeTangentClifford x v) := by
  let a : ℂ := -(s.metric.inner x v v : ℂ)
  have ha : a ≠ 0 := s.metric_complex_ne_zero x v hv
  let R : (s.chiralSpinorCore 1).Fiber x → (s.chiralSpinorCore (-1)).Fiber x :=
    fun ψ => a⁻¹ • s.positiveTangentClifford x v ψ
  have hleft : Function.LeftInverse R (s.negativeTangentClifford x v) := by
    intro ψ
    change a⁻¹ • s.positiveTangentClifford x v (s.negativeTangentClifford x v ψ) = ψ
    rw [s.positive_negativeTangentClifford]
    change a⁻¹ • (a • ψ) = ψ
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hright : Function.RightInverse R (s.negativeTangentClifford x v) := by
    intro ψ
    change s.negativeTangentClifford x v (a⁻¹ • s.positiveTangentClifford x v ψ) = ψ
    rw [map_smul, s.negative_positiveTangentClifford]
    change a⁻¹ • (a • ψ) = ψ
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

end Smoothability.TangentSpinLift
