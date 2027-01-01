/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarExponentialMass
import Mathlib.Probability.Moments.Basic

/-! # Mass retained by an actual potential sublevel set

The exponential moment gives the low-potential portion of the center ball
in Bamler III, `Cl_nabzizj_geq_la2`, without a separate volume upper bound.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A dimensional upper tail for the actual potential on a smaller
selfsimilarity band. No Nash lower bound or connectedness is required. -/
theorem IsAlmostSelfsimilar.kernelPotential_tail_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hδε : δ ≤ ε)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (Z : ℝ) :
    (conjugateKernelMeasure S.family.metric K T p t).real
      {x | Z ≤ kernelPotential S.family.metric K t T p x} ≤
        Real.exp ((Module.finrank ℝ E : ℝ) + 1 - Z / 2) := by
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hat := ha.trans (hstart.trans ht.1)
  have htT := (ht.2.trans hend).trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  let ν := conjugateKernelMeasure S.family.metric K T p t
  let f := kernelPotential S.family.metric K t T p
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hc : Continuous f := (kernelPotential_contMDiff hK hat htT hTb p).continuous
  have hi : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * f x)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := ProbabilityTheory.measure_ge_le_exp_mul_mgf Z (by norm_num : (0 : ℝ) ≤ 1 / 2) hi
  have he := h.integral_exp_potential_le hS hK hg ha hTb hflow hδε
    (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) ht
  change _ ≤ Real.exp (-(1 / 2 : ℝ) * Z) * (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) at hb
  apply (hb.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- Intersecting any set with the actual potential sublevel loses at most
the dimensional exponential tail. In particular, a center ball with
mass at least one half retains mass at least three eighths once this
tail is at most one eighth. -/
theorem IsAlmostSelfsimilar.kernelPotential_sublevel_inter_mass_ge
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hδε : δ ≤ ε)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (B : Set M) (Z : ℝ) :
    let ν := conjugateKernelMeasure S.family.metric K T p t
    ν.real B - Real.exp ((Module.finrank ℝ E : ℝ) + 1 - Z / 2) ≤
      ν.real (B ∩ {x | kernelPotential S.family.metric K t T p x ≤ Z}) := by
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hat := ha.trans (hstart.trans ht.1)
  have htT := (ht.2.trans hend).trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  let ν := conjugateKernelMeasure S.family.metric K T p t
  let f := kernelPotential S.family.metric K t T p
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hc : Continuous f := (kernelPotential_contMDiff hK hat htT hTb p).continuous
  have hm := measureReal_inter_add_sdiff (μ := ν) (s := B) (t := {x | f x ≤ Z})
    (measurableSet_le hc.measurable measurable_const)
  have htail := h.kernelPotential_tail_le hS hK hg ha hTb hflow hδε ht Z
  have hsub : B \ {x | f x ≤ Z} ⊆ {x | Z ≤ f x} := by
    intro x hx
    exact (lt_of_not_ge (show ¬ f x ≤ Z from hx.2)).le
  have hbad := (measureReal_mono hsub).trans htail
  change ν.real B - _ ≤ ν.real (B ∩ {x | f x ≤ Z})
  linarith only [hm, hbad]

end RicciFlow.Bamler.Structure
