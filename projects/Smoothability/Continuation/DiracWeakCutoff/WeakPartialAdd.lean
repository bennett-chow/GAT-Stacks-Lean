import Continuation.DiracH1CutoffJets.Analysis.VectorWeakDerivative
import Mathlib.Tactic.NormNum

/-! Addition and almost-everywhere transport for the existing derivative-first weak partial. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The original weak-partial predicate is unchanged by a.e. equality of derivative and value. -/
theorem HasWeakPartialDeriv.congr_ae {i : Fin d} {Ω : Set E} {g f g' f' : E → ℝ}
    (h : HasWeakPartialDeriv i g f Ω)
    (hg : g' =ᵐ[volume.restrict Ω] g) (hf : f' =ᵐ[volume.restrict Ω] f) :
    HasWeakPartialDeriv i g' f' Ω := by
  intro φ hφ hc hΩ
  have hfv : (∫ x in Ω, f' x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx])
  have hgv : (∫ x in Ω, g' x * φ x) = ∫ x in Ω, g x * φ x :=
    integral_congr_ae (hg.mono fun x hx => by dsimp only; rw [hx])
  exact hfv.trans ((h φ hφ hc hΩ).trans (congrArg (fun r : ℝ => -r) hgv.symm))

/-- Add genuine weak partials when the four functions are locally integrable.
These hypotheses justify the two sums of integrals in the original predicate. -/
theorem HasWeakPartialDeriv.add_of_locallyIntegrable
    {i : Fin d} {Ω : Set E} {g₁ f₁ g₂ f₂ : E → ℝ}
    (h₁ : HasWeakPartialDeriv i g₁ f₁ Ω) (h₂ : HasWeakPartialDeriv i g₂ f₂ Ω)
    (hf₁ : LocallyIntegrable f₁ (volume.restrict Ω))
    (hf₂ : LocallyIntegrable f₂ (volume.restrict Ω))
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    HasWeakPartialDeriv i (fun x => g₁ x + g₂ x) (fun x => f₁ x + f₂ x) Ω := by
  intro φ hφ hc hΩ
  have hdφ : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hf₁' : Integrable
      (fun x => f₁ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
    simpa only [smul_eq_mul, mul_comm] using
      hf₁.integrable_smul_left_of_hasCompactSupport hdφ hdc
  have hf₂' : Integrable
      (fun x => f₂ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
    simpa only [smul_eq_mul, mul_comm] using
      hf₂.integrable_smul_left_of_hasCompactSupport hdφ hdc
  have hg₁' : Integrable (fun x => g₁ x * φ x) (volume.restrict Ω) := by
    simpa only [smul_eq_mul, mul_comm] using
      hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have hg₂' : Integrable (fun x => g₂ x * φ x) (volume.restrict Ω) := by
    simpa only [smul_eq_mul, mul_comm] using
      hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  simp only [add_mul]
  rw [integral_add hf₁' hf₂', integral_add hg₁' hg₂', h₁ φ hφ hc hΩ, h₂ φ hφ hc hΩ,
    neg_add]

end DeGiorgi
namespace Smoothability.DiracWeakCutoff
open IndexTheory.Index.HermitianSectionH1
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Add two actual L2-valued weak-partial pairs, with the derivative argument first. -/
theorem weak_partial_add_Lp (i : Fin d)
    (G₁ U₁ G₂ U₂ : Lp W 2 (volume : Measure E))
    (h₁ : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G₁ x)) (fun x => L (U₁ x)) Set.univ)
    (h₂ : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G₂ x)) (fun x => L (U₂ x)) Set.univ) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((G₁ + G₂) x)) (fun x => L ((U₁ + U₂) x)) Set.univ := by
  intro L
  have h := (h₁ L).add_of_locallyIntegrable (h₂ L)
    (by simpa only [Measure.restrict_univ] using
      (clm_memLp L (Lp.memLp U₁)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (by simpa only [Measure.restrict_univ] using
      (clm_memLp L (Lp.memLp U₂)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (by simpa only [Measure.restrict_univ] using
      (clm_memLp L (Lp.memLp G₁)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (by simpa only [Measure.restrict_univ] using
      (clm_memLp L (Lp.memLp G₂)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hG : (fun x => L ((G₁ + G₂) x)) =ᵐ[volume]
      fun x => L (G₁ x) + L (G₂ x) := by
    filter_upwards [Lp.coeFn_add G₁ G₂] with x hx
    rw [hx, Pi.add_apply, map_add]
  have hU : (fun x => L ((U₁ + U₂) x)) =ᵐ[volume]
      fun x => L (U₁ x) + L (U₂ x) := by
    filter_upwards [Lp.coeFn_add U₁ U₂] with x hx
    rw [hx, Pi.add_apply, map_add]
  exact h.congr_ae (by simpa only [Measure.restrict_univ] using hG)
    (by simpa only [Measure.restrict_univ] using hU)

end Smoothability.DiracWeakCutoff
