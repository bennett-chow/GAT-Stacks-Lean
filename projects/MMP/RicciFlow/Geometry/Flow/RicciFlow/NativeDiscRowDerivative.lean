/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowLift

/-! # Tangential kernel by an open projection -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- Local polynomial dependence for every projection forces
a nonzero kernel on the actual branch differential. -/
def nativeDiscRowDerivativeContract [Algebra ℂ A] : Prop :=
  ∀ n : ℕ,
    ∀ (m : ℕ) (e : Model n → A →ₐ[ℂ] ℂ) (z : Fin m → A) (y : Model n)
      (L : Model n →L[ℂ] (Fin m → ℂ)),
      HasStrictFDerivAt (fun w i => e w (z i)) L y →
      (∀ t : Fin n → A, ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧
        ∀ᶠ w in 𝓝 y, e w (MvPolynomial.aeval t p) = 0) →
      ∃ v : Model n, v ≠ 0 ∧ L v = 0

private lemma polynomial_germ {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {y : Fin n → ℂ}
    (h : ∀ᶠ z in 𝓝 y, MvPolynomial.eval z p = 0) : p = 0 := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp h
  rw [ball_pi _ hr] at hr'
  apply MvPolynomial.funext_set (fun i => Metric.ball (y i) r)
    (fun i => infinite_of_mem_nhds (y i) (Metric.ball_mem_nhds _ hr))
  intro z hz
  rw [map_zero]
  exact hr' hz

private lemma projected_coordinates [Algebra ℂ A] {n m : ℕ} (z : Fin m → A)
    (T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) :
    ∃ t : Fin n → A, ∀ f : A →ₐ[ℂ] ℂ, f ∘ t = T (f ∘ z) := by
  let b (j : Fin m) : Fin m → ℂ := Pi.single j 1
  refine ⟨fun i => ∑ j, (T (b j) i) • z j, ?_⟩
  intro f
  have he : (∑ j, f (z j) • b j) = f ∘ z := by
    funext i
    simp [b, Finset.sum_apply, Pi.single_apply]
  rw [← he, map_sum]
  funext i
  simp only [Function.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma project_left {n m : ℕ} (L : Model n →L[ℂ] (Fin m → ℂ))
    (hi : Function.Injective L) :
    ∃ T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ), (T.comp L).range = ⊤ := by
  obtain ⟨g, hg⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let T := e.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap g)
  refine ⟨T, LinearMap.range_eq_top.mpr ?_⟩
  intro w
  refine ⟨e.symm w, ?_⟩
  change e ((g.comp L.toLinearMap) (e.symm w)) = w
  rw [hg, LinearMap.id_apply, e.apply_symm_apply]

/-- Project by a left inverse to the proposed injection.
The resulting open image contradicts local polynomial dependence. -/
theorem native_disc_row_derivative [Algebra ℂ A] : nativeDiscRowDerivativeContract A := by
  intro n m e z y L hd hr
  by_contra! he
  have hi : Function.Injective L := by
    intro u v huv
    by_contra hv
    exact he (u - v) (sub_ne_zero.mpr hv) (by rw [map_sub, huv, sub_self])
  obtain ⟨T, hT⟩ := project_left L hi
  obtain ⟨t, ht⟩ := projected_coordinates A z T
  obtain ⟨p, hp, h⟩ := hr t
  let F := fun w i => e w (z i)
  have hf : HasStrictFDerivAt (T ∘ F) (T.comp L) y := T.hasStrictFDerivAt.comp y hd
  apply hp
  apply polynomial_germ (y := (T ∘ F) y)
  rw [← hf.map_nhds_eq_of_surj hT, Filter.eventually_map]
  filter_upwards [h] with w hw
  have hmap : (MvPolynomial.aeval ((e w) ∘ t) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) =
      (e w).comp (MvPolynomial.aeval t) := by ext; simp
  rw [ht] at hmap
  exact (DFunLike.congr_fun hmap p).trans hw

end DifferentialGeometry.PDE.RicciFlow
end
