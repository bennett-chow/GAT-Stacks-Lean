/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltApproximation
import RicciFlow.Analysis.Elliptic.RegularLogVolume

/-! # The approximate matrix law from a linear perturbation of the class -/

open Filter Real Set Topology
open scoped ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Z] {d n : ℕ}
  {C : RegularMassChart X Y n} {τ σ : Measure X}
  {v : Y → ℝ} {h : ℝ} {U : ℕ → Y → ℝ}
  {κ : X → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ} {a : Fin d → ℝ}
  {δ : ℕ → ℝ} {old : ℕ → X → ℝ}

/-- The reference density in regular coordinates has factor r. At a
fixed point the background is perturbed by δ times a fixed matrix.
The potentials U need agree with the lifted solutions only on the
regular part. -/
def HasSectionEquation (C : RegularMassChart X Y n) (τ σ : Measure X) (κ : X → Z)
    (b : Z → ℝ) (ρ : Fin d → Z → ℝ) (a : Fin d → ℝ) (δ : ℕ → ℝ)
    (U : ℕ → Y → ℝ) (old : ℕ → X → ℝ) (h : ℝ)
    (H : X → Matrix (Fin n) (Fin n) ℂ) (r : X → ℝ) : Prop :=
  Continuous r ∧ (∀ x, 0 < r x) ∧
    σ = τ.withDensity (fun x => ENNReal.ofReal (r x * sectionVolume b ρ a 0 (κ x))) ∧
    ∀ j x, let G := C.jetMatrix x (U j) (C.background x + δ j • H x)
      G.PosDef ∧ G.topCoefficient = r x * sectionVolume b ρ a (δ j) (κ x) *
        exp ((U j (C.inclusion x) - old j x) / (2 * h))

/-- The log density and the background converge before extracting a
subsequence of potentials. The background term is small pointwise. -/
theorem HasSectionEquation.law [OpensMeasurableSpace X]
    {H : X → Matrix (Fin n) (Fin n) ℂ} {r : X → ℝ}
    (eq : C.HasSectionEquation τ σ κ b ρ a δ U old h H r)
    (lift : IsRegularLift κ ρ) (data : HasDivisorWeights b ρ a)
    (small : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (prev : ∀ x, Tendsto (fun j => old j x) atTop (𝓝 (v (C.inclusion x)))) :
    ∃ F : X → ℝ, Measurable F ∧ σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
      C.HasApproximateLaw U h v F := by
  obtain ⟨cr, pr, mass, law⟩ := eq
  have c : Continuous (fun x => log (r x * sectionVolume b ρ a 0 (κ x))) :=
    (lift.log_volume data cr pr).comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, le_rfl, zero_le_one⟩)
  refine ⟨_, c.measurable, ?_, ?_⟩
  · have pos (x : X) : 0 < r x * sectionVolume b ρ a 0 (κ x) :=
      mul_pos (pr _) (mul_pos (data.positive _) (Finset.prod_pos fun i _ =>
        rpow_pos_of_pos (by simpa using lift.away i x) _))
    simpa only [exp_log (pos _)] using mass
  intro x
  refine ⟨fun j => C.background x + δ j • H x, fun j => old j x, _,
    ?_, prev x, lift.limit data cr pr small lim x, Eventually.of_forall fun j =>
    ⟨(law j x).1.posSemidef, ?_⟩⟩
  · simpa using (tendsto_const_nhds (x := C.background x)).add (lim.smul_const (H x))
  have pos := mul_pos (pr x) (data.smooth_positive (small j).1 (κ x))
  simp only [(law j x).2, exp_add, exp_log pos]

end MeasureTheory.RegularMassChart
