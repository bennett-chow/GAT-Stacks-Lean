/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Convolution
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.Commutator

/-! # Exact commutator formula for smoothing a weak divergence equation -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)

def HasFrameDivergence (b : ι → E) (U : Set E) (Y : ι → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y, ψ y * f y + ∑ i, fderiv ℝ ψ y (b i) * Y i y) = 0

theorem HasFrameDivergence.kernelAverage_eq_sum {b : ι → E} {U : Set E} {Y : ι → E → ℝ} {f : E → ℝ}
    (h : HasFrameDivergence b U Y f) (hY : ∀ i, Continuous (Y i)) (hf : Continuous f)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E)
    (hs : ∀ y, x - y ∈ tsupport η → y ∈ U) :
    kernelAverage η f x = ∑ i, kernelAverage (fun z => fderiv ℝ η z (b i)) (Y i) x := by
  let T := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ := η ∘ T
  have hψ : ContDiff ℝ ∞ ψ := hη.comp (contDiff_const.add contDiff_id.neg)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph T
  have hsψ : tsupport ψ ⊆ U := fun y hy => hs y (by
    simpa [T, sub_eq_add_neg] using tsupport_comp_subset_preimage η T.continuous hy)
  have hd y i : fderiv ℝ ψ y (b i) = -fderiv ℝ η (x - y) (b i) := by
    have hp := (hη.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have heq : ψ = η ∘ (fun y => x - y) := by ext; simp [ψ, T, sub_eq_add_neg]
    rw [heq, hp.fderiv]
    simp
  have hInt := h ψ hψ hcψ hsψ
  let A z := η z * f (x - z)
  let B i z := fderiv ℝ η z (b i) * Y i (x - z)
  have h0 : (∫ z, A z - ∑ i, B i z) = 0 := by
    rw [← integral_sub_left_eq_self (fun z => A z - ∑ i, B i z) volume x]
    apply Eq.trans _ hInt
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hψval : ψ y = η (x - y) := by simp [ψ, T, sub_eq_add_neg]
    simp only [A, B, sub_sub_cancel, hd, neg_mul, Finset.sum_neg_distrib, hψval]
    abel
  have hAi : Integrable A := integrable_kernelAverage_integrand hη.continuous hc hf x
  have hBi i : Integrable (B i) := integrable_kernelAverage_integrand
    ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((hc.fderiv ℝ).comp_left (g := fun a : E →L[ℝ] ℝ => a (b i)) rfl) (hY i) x
  rw [integral_sub hAi (integrable_finsetSum _ fun i _ => hBi i),
    integral_finsetSum _ fun i _ => hBi i, sub_eq_zero] at h0
  exact h0

theorem kernelAverage_commutator_identity {w a v : E → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (ha : Continuous a) (hv : Continuous v) (x : E) :
    a x * kernelAverage w v x = kernelAverage w (fun y => a y * v y) x +
      coefficientCommutator w a v x := by
  rw [kernelAverage, kernelAverage, coefficientCommutator, ← integral_const_mul,
    ← integral_add (integrable_kernelAverage_integrand hw hc (f := fun y => a y * v y)
      (ha.mul hv) x)
      (commutator_integrand_integrable hw hc ha hv x)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [smul_eq_mul]; ring)

theorem HasFrameDivergence.mollified_operator {b : ι → E} {U : Set E} {A : ι → ι → E → ℝ}
    {u f : E → ℝ} (h : HasFrameDivergence b U
      (fun i y => ∑ j, A i j y * fderiv ℝ u y (b j)) f)
    (hA : ∀ i j, Continuous (A i j)) (hu : ContDiff ℝ 1 u) (huS : HasCompactSupport u)
    (hf : Continuous f) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : E)
    (hs : ∀ y, x - y ∈ tsupport η → y ∈ U) :
    (∑ i, ∑ j, A i j x * fderiv ℝ (fun y => fderiv ℝ (kernelAverage η u) y (b j)) x (b i)) =
      kernelAverage η f x + ∑ i, ∑ j, coefficientCommutator (fun z => fderiv ℝ η z (b i))
        (A i j) (fun z => fderiv ℝ u z (b j)) x := by
  let v j (z : E) := fderiv ℝ u z (b j)
  let w i (z : E) := fderiv ℝ η z (b i)
  have hv j : Continuous (v j) := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw i : Continuous (w i) := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsW i : HasCompactSupport (w i) :=
    (hc.fderiv ℝ).comp_left (g := fun a : E →L[ℝ] ℝ => a (b i)) rfl
  have hdiv := h.kernelAverage_eq_sum
    (fun i => continuous_finsetSum _ fun j _ => (hA i j).mul (hv j))
    hf hη hc x hs
  have hid i : kernelAverage (w i) (fun y => ∑ j, A i j y * v j y) x =
      ∑ j, kernelAverage (w i) (fun y => A i j y * v j y) x := by
    simp only [kernelAverage, smul_eq_mul, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ =>
      integrable_kernelAverage_integrand (hw i) (hsW i) ((hA i j).mul (hv j)) x
  have hd i j : fderiv ℝ (fun y => fderiv ℝ (kernelAverage η u) y (b j)) x (b i) =
      kernelAverage (w i) (v j) x := by
    rw [directional_kernelAverage hη.continuous hu huS]
    exact congrFun (directional_kernelAverage_left (hη.of_le (by simp)) hc (hv j) (b i)) x
  simp_rw [hd, kernelAverage_commutator_identity (hw _) (hsW _) (hA _ _) (hv _) x,
    Finset.sum_add_distrib]
  rw [hdiv]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (hid i).symm) rfl

end DifferentialGeometry.HarmonicRadius
