/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The tangent space to the original regular fiber and transversality of a second function. -/

noncomputable section

open Set Bundle Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E F K H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The derivative of the inclusion of the smooth level has image equal to
the full kernel of the original derivative, in the original tangent space. -/
theorem range_mfderiv_submersionFiberInclusion_eq_ker
    (f : M → F) (y : F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (h : ∀ x, f x = y → _root_.Manifold.IsSubmersionAtOfComplement K I 𝓘(ℝ, F) ∞ f x)
    (hreg : ∀ x, f x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x))
    (x : {z : M // f z = y}) :
    letI := submersionFiberChartedSpace f y h
    LinearMap.range (mfderiv 𝓘(ℝ, K) I (Subtype.val : {z : M // f z = y} → M) x).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, F) f x.val).toLinearMap := by
  let := submersionFiberChartedSpace f y h
  let := submersionFiberIsManifold f y h
  let i := (Subtype.val : {z : M // f z = y} → M)
  let A := mfderiv 𝓘(ℝ, K) I i x
  let B := mfderiv I 𝓘(ℝ, F) f x.val
  have hi := contMDiff_submersionFiberInclusion f y h
  have hdim := (h x.val x.property).equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hdim
  have hz : B.comp A = 0 := by
    have hh := mfderiv_comp x ((hf x.val).mdifferentiableAt (by simp))
      ((hi x).mdifferentiableAt (by simp))
    have he : f ∘ i = fun _ => y := funext fun t => t.property
    change B.comp A = 0
    calc
      _ = mfderiv 𝓘(ℝ, K) 𝓘(ℝ, F) (f ∘ i) x := hh.symm
      _ = 0 := by rw [he]; exact mfderiv_const
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hz v
  · have hA := LinearMap.finrank_range_of_inj (f := A.toLinearMap)
      (mfderiv_submersionFiberInclusion_injective f y h x)
    have hB := B.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hreg x.val x.property), finrank_top] at hB
    change Module.finrank ℝ F + Module.finrank ℝ (LinearMap.ker B.toLinearMap) =
      Module.finrank ℝ E at hB
    change Module.finrank ℝ (LinearMap.range A.toLinearMap) = Module.finrank ℝ K at hA
    change Module.finrank ℝ (LinearMap.ker B.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range A.toLinearMap)
    omega

omit [IsManifold I ∞ M] in
/-- Surjectivity of the joint first derivative makes the height a regular
function on the smooth fiber. -/
theorem mfderiv_height_on_submersionFiber_ne_zero
    (f : M → F) (y : F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (h : ∀ x, f x = y → _root_.Manifold.IsSubmersionAtOfComplement K I 𝓘(ℝ, F) ∞ f x)
    (hr : ∀ x, f x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x))
    (b : M → ℝ) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : {z : M // f z = y})
    (hpair : Function.Surjective ((mfderiv I 𝓘(ℝ, F) f x.val).prod (mfderiv I 𝓘(ℝ) b x.val))) :
    letI := submersionFiberChartedSpace f y h
    mfderiv 𝓘(ℝ, K) 𝓘(ℝ) (fun t : {z : M // f z = y} => b t.val) x ≠ 0 := by
  let := submersionFiberChartedSpace f y h
  let := submersionFiberIsManifold f y h
  let i := (Subtype.val : {z : M // f z = y} → M)
  let A := mfderiv 𝓘(ℝ, K) I i x
  obtain ⟨v, hv⟩ := hpair (0, (1 : ℝ))
  have hfv : mfderiv I 𝓘(ℝ, F) f x.val v = 0 := congrArg Prod.fst hv
  have hbv : mfderiv I 𝓘(ℝ) b x.val v = (1 : ℝ) := congrArg Prod.snd hv
  have hvA : v ∈ LinearMap.range A.toLinearMap := by
    rw [show LinearMap.range A.toLinearMap = _ from
      range_mfderiv_submersionFiberInclusion_eq_ker f y hf h hr x]
    exact hfv
  obtain ⟨w, hw⟩ := hvA
  intro hz
  have hd := mfderiv_comp_apply x ((hb x.val).mdifferentiableAt (by simp))
    (((contMDiff_submersionFiberInclusion f y h) x).mdifferentiableAt (by simp)) w
  change mfderiv 𝓘(ℝ, K) 𝓘(ℝ) (fun t : {z : M // f z = y} => b t.val) x w =
    mfderiv I 𝓘(ℝ) b x.val (A w) at hd
  change A w = v at hw
  rw [hz, zero_apply, hw, hbv] at hd
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hd

end DifferentialGeometry.Topology.Manifold
