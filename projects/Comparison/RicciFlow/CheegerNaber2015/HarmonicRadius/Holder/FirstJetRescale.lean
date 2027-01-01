/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.FluxIntegration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalized first-jet blowups and the rescaled scalar divergence equation -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zoom (x : E) (r : ℝ) (z : E) : E := x + r • z

def firstJetBlowup (u : E → ℝ) (x : E) (r q : ℝ) (z : E) : ℝ :=
  (q / r) * (u (zoom x r z) - u x - r * fderiv ℝ u x z)

theorem hasFDerivAt_zoom (x : E) (r : ℝ) (z : E) :
    HasFDerivAt (zoom x r) (r • ContinuousLinearMap.id ℝ E) z :=
  ((hasFDerivAt_id z).const_smul r).const_add x

theorem contDiff_firstJetBlowup {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) (r q : ℝ) :
    ContDiff ℝ ∞ (firstJetBlowup u x r q) := by
  unfold firstJetBlowup zoom
  fun_prop

theorem fderiv_firstJetBlowup {u : E → ℝ} (x : E) {r : ℝ} (hr : r ≠ 0) (q : ℝ) (z : E)
    (hu : DifferentiableAt ℝ u (zoom x r z)) :
    fderiv ℝ (firstJetBlowup u x r q) z = q • (fderiv ℝ u (zoom x r z) - fderiv ℝ u x) := by
  have h1 := hu.hasFDerivAt.comp z (hasFDerivAt_zoom x r z)
  have h2 := ((fderiv ℝ u x).hasFDerivAt (x := z)).const_smul r
  have hh := (((h1.sub_const (u x)).sub h2).const_smul (q / r)).fderiv
  apply hh.trans
  ext v
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

@[simp] theorem firstJetBlowup_zero (u : E → ℝ) (x : E) (r q : ℝ) :
    firstJetBlowup u x r q 0 = 0 := by
  simp [firstJetBlowup, zoom]

variable {n : ℕ}

theorem partialDeriv_comp_zoom (i : ModelIndex n) {f : Coordinates n → ℝ} (x z : Coordinates n)
    (r : ℝ) (hf : DifferentiableAt ℝ f (zoom x r z)) :
    partialDeriv i (f ∘ zoom x r) z = r * partialDeriv i f (zoom x r z) := by
  simp only [partialDeriv, fderiv_comp z hf (hasFDerivAt_zoom x r z).differentiableAt,
    (hasFDerivAt_zoom x r z).fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

theorem partialDeriv_firstJetBlowup (i : ModelIndex n) (u : Coordinates n → ℝ)
    (x z : Coordinates n) {r : ℝ} (hr : r ≠ 0) (q : ℝ)
    (hu : DifferentiableAt ℝ u (zoom x r z)) :
    partialDeriv i (firstJetBlowup u x r q) z =
      q * (partialDeriv i u (zoom x r z) - partialDeriv i u x) := by
  simp only [partialDeriv, fderiv_firstJetBlowup x hr q z hu, smul_apply,
    sub_apply, smul_eq_mul]

theorem rescaled_flux_divergence {u : Coordinates n → ℝ}
    {a : ModelIndex n → ModelIndex n → Coordinates n → ℝ} {U : Set (Coordinates n)}
    (hU : IsOpen U) (hu : ContDiff ℝ ∞ u) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (x z : Coordinates n) {r : ℝ} (hr : r ≠ 0) (q : ℝ) (hz : zoom x r z ∈ U) :
    coordinateDiv (coordinateFlux (fun i j => a i j ∘ zoom x r) (firstJetBlowup u x r q)) z =
      (q * r) * (coordinateDiv (coordinateFlux a u) (zoom x r z) -
        ∑ i, ∑ j, partialDeriv i (a i j) (zoom x r z) * partialDeriv j u x) := by
  let Z := zoom x r
  have hda (i j) := ((ha i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hY (i) := ((contDiffOn_coordinateFlux hU ha hu.contDiffOn i).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by simp)
  let C (i : ModelIndex n) (y : Coordinates n) := ∑ j, a i j y * partialDeriv j u x
  have hC (i) : DifferentiableAt ℝ (C i) (Z z) :=
    DifferentiableAt.fun_sum fun j _ => (hda i j).mul_const _
  have hcomp (i) : coordinateFlux (fun i j => a i j ∘ Z) (firstJetBlowup u x r q) i =
      fun z => q * ((coordinateFlux a u i - C i) ∘ Z) z := by
    funext y
    simp only [coordinateFlux, C, Function.comp_apply, Pi.sub_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, partialDeriv_firstJetBlowup _ u x y hr q (hu.differentiable (by simp) _)]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc' (i) : partialDeriv i (C i) (Z z) =
      ∑ j, partialDeriv i (a i j) (Z z) * partialDeriv j u x := by
    change fderiv ℝ (fun y => ∑ j, a i j y * partialDeriv j u x) (Z z) (modelBasis n i) = _
    rw [fderiv_fun_sum (A := fun j y => a i j y * partialDeriv j u x)
      (fun j _ => (hda i j).mul_const _), sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul_const (hda i j), smul_apply, smul_eq_mul, mul_comm]
    rfl
  change ∑ i, partialDeriv i (coordinateFlux (fun i j => a i j ∘ Z) _ i) z = _
  simp only [hcomp, coordinateDiv, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiff := (hY i).sub (hC i)
  rw [partialDeriv, fderiv_const_mul (hdiff.comp z (hasFDerivAt_zoom x r z).differentiableAt) q]
  change q * partialDeriv i ((coordinateFlux a u i - C i) ∘ Z) z = _
  rw [partialDeriv_comp_zoom _ _ _ _ hdiff]
  change q * (r * partialDeriv i (fun y => coordinateFlux a u i y - C i y) (Z z)) = _
  rw [partialDeriv_sub (hY i) (hC i), hc']
  ring

end DifferentialGeometry.HarmonicRadius
