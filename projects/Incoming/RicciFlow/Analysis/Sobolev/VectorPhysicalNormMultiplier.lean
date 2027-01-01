/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import Mathlib.MeasureTheory.Function.Holder

/-! # Native vector physical norm under scalar multiplication -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2.VectorPhysicalNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def scalarLpMultiplier {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : MemLp φ ⊤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => hφ.toLp φ • f
      map_add' := fun f g => Lp.add_smul (hφ.toLp φ) f g
      map_smul' := fun r f => (Lp.smul_comm r (hφ.toLp φ) f).symm }
    ‖hφ.toLp φ‖ (fun f => Lp.norm_smul_le (hφ.toLp φ) f)

private lemma scalarLpMultiplier_coeFn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : MemLp φ ⊤ μ) (f : Lp ℝ 2 μ) :
    (scalarLpMultiplier hφ f : X → ℝ) =ᵐ[μ] fun x => φ x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hφ.toLp φ) f, hφ.coeFn_toLp] with x hm hx
  exact hm.trans (congrArg (fun z : ℝ => z * f x) hx)

private lemma norm_core (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    N (compactTangentTensorEquiv g V) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (V.val x) (V.val x))) := by
  have he := congrArg Subtype.val ((compactTangentTensorEquiv g).symm_apply_apply V)
  change reconstructVectorField g (compactTangentTensorEquiv g V) = V.val at he
  simpa only [he] using hc (compactTangentTensorEquiv g V)

/-- The native physical norm commutes with a bounded smooth scalar multiplier. -/
theorem physical_vector_norm_mul
    (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (u : TensorL2 1 0 g) :
    N (vectorL2Mul g φ hφ A hA ha u) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => |φ x| * N u x := by
  have hm : MemLp (fun x => |φ x|) ⊤ (riemannianVolumeMeasure I M g) :=
    memLp_top_of_bound hφ.continuous.abs.aestronglyMeasurable A
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using ha x)
  let L := scalarLpMultiplier hm
  have he : N (vectorL2Mul g φ hφ A hA ha u) = L (N u) := by
    refine (denseRange_compactTangentTensorL2 g).induction_on u
      (isClosed_eq (hN.continuous.comp (vectorL2Mul g φ hφ A hA ha).continuous)
        (L.continuous.comp hN.continuous)) ?_
    intro V
    rw [vectorL2Mul_core]
    apply Lp.ext
    filter_upwards [norm_core g N hcore (compactTangentMul φ hφ V),
      scalarLpMultiplier_coeFn hm (N (compactTangentTensorEquiv g V)),
      norm_core g N hcore V] with x hx hl hn
    rw [hx, hl, hn]
    exact Geometry.Riemannian.sqrt_inner_smul g x (φ x) (V.val x)
  rw [he]
  exact scalarLpMultiplier_coeFn hm (N u)

/-- A vector dominated by a positive row has unit-bounded native quotient norm. -/
theorem physical_vector_norm_quotient_le_one
    (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (u : TensorL2 1 0 g)
    (hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M g, N u x ≤ k x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (vectorL2Mul g (fun y => (k y)⁻¹)
        (k.contMDiff.inv₀ (fun y => (hpos y).ne')) B hB hb u) x ≤ 1 := by
  have he := physical_vector_norm_mul g N hN hcore (fun x => (k x)⁻¹)
    (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb u
  filter_upwards [he, hdom] with x hx hd
  rw [hx, abs_of_pos (inv_pos.mpr (hpos x))]
  have hh := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (hpos x).le)
  simpa only [inv_mul_cancel₀ (hpos x).ne'] using hh

end DifferentialGeometry.Integral.L2.VectorPhysicalNorm
