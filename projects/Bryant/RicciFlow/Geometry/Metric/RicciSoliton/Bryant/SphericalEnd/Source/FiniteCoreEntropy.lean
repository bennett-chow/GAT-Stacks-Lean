/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.LocalizedHeatEntropy

/-! # Finite-volume local Gibbs comparisons for physical chart cores -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure ν]
  {f : X → ℝ} {c : ℝ}

/-- A finite disjoint family of windows tests the true mean with one reference
potential value on each piece. Its constants are measured in the actual heat
probability and actual, possibly infinite, ambient reference volume. -/
theorem mean_potential_le_finite_core_partition (hc : 0 < c) (hfm : Measurable f)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (c * Real.exp (-f x))))
    (hf : MemLp f 2 ν) (F : Finset ℕ) (K : ℕ → Set X) (w : ℕ → ℝ)
    (hm : ∀ i ∈ F, MeasurableSet (K i)) (hd : (F : Set ℕ).PairwiseDisjoint K)
    (hfin : ∀ i ∈ F, μ (K i) ≠ ⊤) (hp : 0 < ∑ i ∈ F, ν.real (K i)) :
    let p := ∑ i ∈ F, ν.real (K i)
    (∫ x, f x ∂ν) ≤ (∑ i ∈ F, ν.real (K i) * w i) / p +
      Real.log ((c * ∑ i ∈ F, μ.real (K i) * Real.exp (-w i)) / p) +
      Real.sqrt ((1 - p) / p * variance f ν) := by
  classical
  intro p
  let H (x : X) := ∑ i ∈ F, (K i).indicator (fun _ => w i) x
  have hH (i : ℕ) (hi : i ∈ F) : EqOn H (fun _ => w i) (K i) := by
    intro x hx
    change ∑ k ∈ F, _ = _
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => ?_),indicator_of_mem hx]
    exact indicator_of_notMem (fun hy => Set.disjoint_left.mp (hd hj hi hji) hy hx) _
  have hG (i : ℕ) (hi : i ∈ F) :
      EqOn (fun x => Real.exp (- H x)) (fun _ => Real.exp (-w i)) (K i) :=
    fun x hx => congrArg (fun v => Real.exp (-v)) (hH i hi hx)
  let W := ⋃ i ∈ F, K i
  have hmW : MeasurableSet W := F.measurableSet_biUnion hm
  have he : ν.real W = p :=
    measureReal_biUnion_finset hd hm (fun i _ => measure_ne_top ν (K i))
  have hHi (i : ℕ) (hi : i ∈ F) : IntegrableOn H (K i) ν :=
    (integrableOn_congr_fun (hH i hi) (hm i hi)).mpr (integrableOn_const (measure_ne_top _ _))
  have hGi (i : ℕ) (hi : i ∈ F) : IntegrableOn (fun x => Real.exp (-H x)) (K i) μ :=
    (integrableOn_congr_fun (hG i hi) (hm i hi)).mpr (integrableOn_const (hfin i hi))
  have hmain := mean_potential_le_local_partition hc hfm hν hmW (he.symm ▸ hp) hf
    (integrableOn_finset_iUnion.mpr hHi) (integrableOn_finset_iUnion.mpr hGi)
  rw [he] at hmain
  have hI : (∫ x in W, H x ∂ν) = ∑ i ∈ F, ν.real (K i) * w i := by
    rw [show W = _ from rfl,integral_biUnion_finset F hm hd hHi]
    exact Finset.sum_congr rfl fun i hi =>
      (setIntegral_congr_fun (hm i hi) (hH i hi)).trans (setIntegral_const _)
  have hJ : (∫ x in W, Real.exp (-H x) ∂μ) = ∑ i ∈ F, μ.real (K i) * Real.exp (-w i) := by
    rw [show W = _ from rfl,integral_biUnion_finset F hm hd hGi]
    exact Finset.sum_congr rfl fun i hi =>
      (setIntegral_congr_fun (hm i hi) (hG i hi)).trans (setIntegral_const _)
  rwa [hI,hJ] at hmain

end MeasureTheory
