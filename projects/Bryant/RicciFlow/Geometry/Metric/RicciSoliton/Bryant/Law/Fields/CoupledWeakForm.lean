/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CoupledLowerTerms

/-! # The weak divergence equation for each component of the coupled system -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open DeGiorgi

namespace BryantBlueprint

variable {d : ℕ} {J : Type*} [Fintype J]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The weak forcing after transposing all lower-order terms. -/
def adjointComponentRhs {Ω : Set E} {u : J → E → ℝ}
    (hu : ∀ t, MemW1pWitness 2 (u t) Ω) (H : E → ℝ)
    (B : J → Fin d → E → ℝ) (C : J → E → ℝ) (x : E) : ℝ :=
  -H x + ∑ t, ((C t x - ∑ j, componentPartial j (B t j) x) * u t x +
    ∑ j, (-B t j x) * (hu t).weakGrad x j)

/-- A fully transposed chart equation yields the true weak divergence identity
in the first Sobolev space, with explicit first and zeroth couplings. -/
theorem hasWeakDiv_of_component_adjoint {Γ Ω : Set E} (hΓ : IsOpen Γ) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) (hsub : closure Ω ⊆ Γ)
    (A : E → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    {u : J → E → ℝ} (hu : ∀ t, MemW1pWitness 2 (u t) Ω) (t : J) (H : E → ℝ)
    (hH : ContDiffOn ℝ ∞ H Γ) (B : J → Fin d → E → ℝ) (C : J → E → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) Γ) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) Γ)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u t x * (∑ i, componentPartial i (componentTestFlux A ψ i) x) +
        ∑ i, u i x * ((∑ j, B i j x * componentPartial j ψ x) + C i x * ψ x)) =
        ∫ x in Ω, H x * ψ x) :
    MemLp (adjointComponentRhs hu H B C) 2 (volume.restrict Ω) ∧
      HasWeakDiv (fun x => -adjointComponentRhs hu H B C x)
        (fun x => matMulE (A x) ((hu t).weakGrad x)) Ω := by
  let ν := volume.restrict Ω
  let v := fun i x => (C i x - ∑ j, componentPartial j (B i j) x) * u i x +
    ∑ j, (-B i j x) * (hu i).weakGrad x j
  have hHtop : MemLp H ⊤ ν := (hH.continuousOn.mono hsub).memLp_top_of_subset_isCompact
    hK hΩ.measurableSet subset_closure
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono (μ := volume) (subset_closure (s := Ω))).trans_lt hK.measure_lt_top).ne
  have hH2 : MemLp H 2 ν := hHtop.mono_exponent le_top
  have hv (i) : MemLp (v i) 2 ν := by
    have hzero : tsupport (fun _ : E => (0 : ℝ)) ⊆ Ω := by simp
    exact (transpose_component_lower_terms hΓ hΩ hK hsub (hu i) (hB i) (hC i)
      contDiff_const (show HasCompactSupport (fun _ : E => (0 : ℝ)) from HasCompactSupport.zero)
      hzero).1
  refine ⟨hH2.neg.add (memLp_finsetSum _ fun i _ => hv i), ?_⟩
  intro ψ hψ hc hs
  let l := fun i x => u i x * ((∑ j, B i j x * componentPartial j ψ x) + C i x * ψ x)
  have hl (i) : Integrable (l i) ν ∧ (∫ x in Ω, l i x) = ∫ x in Ω, v i x * ψ x :=
    (transpose_component_lower_terms hΓ hΩ hK hsub (hu i) (hB i) (hC i) hψ hc hs).2
  let P := fun x => u t x * ∑ i, componentPartial i (componentTestFlux A ψ i) x
  have hPi (i) : MemLp (componentPartial i (componentTestFlux A ψ i)) 2 ν := by
    apply (componentPartial_smooth (componentTestFlux_smooth hΩ hA hψ hs i) i).continuous
      |>.memLp_of_hasCompactSupport
    have htc : HasCompactSupport (componentTestFlux A ψ i) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (componentTestFlux_tsupport A ψ i)
    exact htc.fderiv_apply ℝ _
  have hP : Integrable P ν := (hu t).memLp.integrable_mul (memLp_finsetSum _ fun i _ => hPi i)
  have htt := hw ψ hψ hc hs
  change (∫ x in Ω, P x + ∑ i, l i x) = ∫ x in Ω, H x * ψ x at htt
  rw [integral_add hP (integrable_finsetSum _ fun i _ => (hl i).1),
    integral_finsetSum _ (fun i _ => (hl i).1)] at htt
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (hl i).2)
  have hI := integral_componentTestFlux A hΩ hA (hu t) hψ hc hs
  have hψ2 : MemLp ψ 2 ν := hψ.continuous.memLp_of_hasCompactSupport hc
  have hHi : Integrable (fun x => H x * ψ x) ν := hH2.integrable_mul hψ2
  have hvi (i) : Integrable (fun x => v i x * ψ x) ν := (hv i).integrable_mul hψ2
  simp only [neg_mul, integral_neg, neg_neg]
  change (∫ x in Ω, ∑ i, matMulE (A x) ((hu t).weakGrad x) i * componentPartial i ψ x) =
    ∫ x in Ω, (-H x + ∑ i, v i x) * ψ x
  simp only [add_mul, neg_mul, Finset.sum_mul]
  have hneg : Integrable (fun x => -(H x * ψ x)) (volume.restrict Ω) := hHi.neg
  rw [integral_add hneg (integrable_finsetSum _ fun i _ => hvi i),
    integral_neg, integral_finsetSum _ (fun i _ => hvi i)]
  change (∫ x in Ω, P x) = -_ at hI
  linarith only [htt, hsum, hI]

end BryantBlueprint
