/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Compactness.LinearHessianLimits
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Smoothness of a global limiting height on a regular steady-flow chart

In local coordinates the derivative of the potential covector satisfies a
linear system. Uniform bounds on the covector, local convergence of metrics
and the rescaled soliton equation bound all its higher derivatives. A single
pointwise limit of the potentials therefore converges smoothly and satisfies
the limiting Hessian equation. This is the compactness step in BCDMZ,
Proposition 3.1, with the additive constants already fixed across charts.
-/
noncomputable section
open Set Filter Topology
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace BryantBlueprint.SphericalEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
private theorem tendsto_at_of_height_jet_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} {g : ℕ → E → V} {g₀ : E → V} (hg : MapCInfConvergenceOnCompacts U g g₀)
    {x : E} (hx : x ∈ U) : Tendsto (fun i => g i x) atTop (𝓝 (g₀ x)) :=
  (tendstoUniformlyOn_of_cPConvergence (hg {x} isCompact_singleton
    (singleton_subset_iff.mpr hx) 0)).tendsto_at (mem_singleton x)

/-- Compactness and passage to the limit in the genuine covector equation
`D(du) = A du + B`. Only the values of the potential need an identified limit. -/
theorem smooth_height_of_linear_hessian {U : Set E} (hU : IsOpen U)
    (f : ℕ → E → ℝ) (u : E → ℝ)
    (A : ℕ → E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (A₀ : E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (b : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hA₀ : ContDiffOn ℝ ∞ A₀ U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hAc : MapCInfConvergenceOnCompacts U A A₀)
    (hbc : MapCInfConvergenceOnCompacts U b (fun _ => 0))
    (hH : ∀ i, EqOn (fderiv ℝ (fderiv ℝ (f i))) (fun x => A i x (fderiv ℝ (f i) x) + b i x) U)
    (hB : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ i x, x ∈ K →
      ‖f i x‖ ≤ C ∧ ‖fderiv ℝ (f i) x‖ ≤ C)
    (hp : ∀ x ∈ U, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    ContDiffOn ℝ ∞ u U ∧ MapCInfConvergenceOnCompacts U f u ∧
      EqOn (fderiv ℝ (fderiv ℝ u)) (fun x => A₀ x (fderiv ℝ u x)) U := by
  have hd (i : ℕ) := (hf i).fderiv_of_isOpen hU (m := ∞) (by simp)
  have hbd (r : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ C : ℝ, ∀ i x, x ∈ K → ‖iteratedFDeriv ℝ r (f i) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hB K hK hKU
    cases r with
    | zero => exact ⟨C,fun i x hx => by simpa only [norm_iteratedFDeriv_zero] using (hC i x hx).1⟩
    | succ r =>
      obtain ⟨D,_,hD⟩ := hAc.exists_iteratedFDeriv_bound hU hA hA₀ hK hKU
      obtain ⟨G,_,hG⟩ := hbc.exists_iteratedFDeriv_bound hU hb contDiffOn_const hK hKU
      obtain ⟨T,hT⟩ := exists_iteratedFDeriv_bound_of_fderiv_eq_clm_apply_add hU hKU
        (fun i => fderiv ℝ (f i)) A b hd hA hb hH ⟨C,fun i x hx => (hC i x hx).2⟩
        (fun k => ⟨D k,hD k⟩) (fun k => ⟨G k,hG k⟩) r
      exact ⟨T,fun i x hx => by simpa only [norm_iteratedFDeriv_fderiv] using hT i x hx⟩
  obtain ⟨σ,w,hσ,hw,hwc⟩ := exists_cInf_subseq_on hU f hf hbd
  have hEq : EqOn u w U := fun x hx => tendsto_nhds_unique ((hp x hx).comp hσ.tendsto_atTop)
    (tendsto_at_of_height_jet_limit hwc hx)
  have hu := hw.congr hEq
  have hc := mapCInfConvergenceOnCompacts_of_pointwise_of_local_jet_bounds hU f u hf hbd hp
  have hdc := hc.fderivOn hU hf hu
  have hddc := hdc.fderivOn hU hd (hu.fderiv_of_isOpen hU (by simp))
  refine ⟨hu,hc,fun x hx => ?_⟩
  have ha := tendsto_at_of_height_jet_limit hAc hx
  have hh := tendsto_at_of_height_jet_limit hdc hx
  have hz := tendsto_at_of_height_jet_limit hbc hx
  have hmul := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E →L[ℝ] ℝ)
    (F := E →L[ℝ] E →L[ℝ] ℝ)).continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hh)
  have hx' := hmul.add hz
  exact tendsto_nhds_unique (tendsto_at_of_height_jet_limit hddc hx)
    (by simpa only [add_zero] using hx'.congr fun n => (hH n hx).symm)

end BryantBlueprint.SphericalEnd
