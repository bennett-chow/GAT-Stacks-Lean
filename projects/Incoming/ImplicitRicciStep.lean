/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ImplicitRicciInputs

/-! # Extracting the Ricci step from a single implicit measure law -/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [SigmaCompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

local notation "I" => 𝓘(ℝ, E)
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

private theorem cancel_weight (g : SmoothRiemannianMetric I G) (p z : G → ℝ)
    (cp : Continuous p) (pp : ∀ x, 0 < p x) (cz : Continuous z)
    (law : kahlerVolume g =
      (adaptedVolume g p).withDensity (fun x => ENNReal.ofReal (Real.exp (z x)))) :
    ∀ x, Real.log (p x) = -z x := by
  let d := fun x => p x * Real.exp (z x)
  have eq : adaptedVolume g (fun _ => 1) = adaptedVolume g d := by
    let c : ℝ := (Module.finrank ℂ E).factorial
    have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have mp : Measurable (fun x => ENNReal.ofReal (c * p x)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul cp).measurable
    have mz : Measurable (fun x => ENNReal.ofReal (Real.exp (z x))) :=
      ENNReal.measurable_ofReal.comp cz.rexp.measurable
    have one : adaptedVolume g (fun _ => 1) = kahlerVolume g := by
      simp only [adaptedVolume, kahlerVolume, mul_one]
    rw [one, law]
    unfold adaptedVolume
    rw [← withDensity_mul _ mp mz]
    congr 1
    funext x
    change ENNReal.ofReal (c * p x) * ENNReal.ofReal (Real.exp (z x)) =
      ENNReal.ofReal (c * (p x * Real.exp (z x)))
    rw [← ENNReal.ofReal_mul (mul_pos hc (pp x)).le, mul_assoc]
  have ident := unique_weight g (fun _ => 1) d continuous_const (cp.mul cz.rexp)
    (fun _ => one_pos) (fun x => mul_pos (pp x) (Real.exp_pos _)) eq
  intro x
  have e : p x * Real.exp (z x) = 1 := (congrFun ident x).symm
  have l := congrArg Real.log e
  rw [Real.log_mul (pp x).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at l
  exact eq_neg_of_add_eq_zero_left l

/-- The same top-power weight determines the logarithmic correction and
the reference curvature, including the factor of two in physical time. -/
theorem implicit_ricci_step (g₀ g : SmoothRiemannianMetric I G) : ImplicitRicciStep g₀ g := by
  intro h₀ hg q hq W pos hw χ curv τ ht A u₀ u old new eq₀ eq law
  let p := fun x => riemannianVolumeDensity g q x * W x
  obtain ⟨cp, pp, mass, hp, frame⟩ := reference_change g q hg hq W pos hw χ curv
  rw [mass] at law
  have z := cancel_weight g p (fun x => (u x - u₀ x) / (2 * τ)) cp pp
    ((new.continuous.sub old.continuous).div_const _) law
  have id₀ : u₀ = fun y => u y + (2 * τ) * Real.log (p y) + 0 := by
    funext y
    rw [z, mul_neg, mul_div_cancel₀ _ (show 2 * τ ≠ 0 by positivity)]
    ring
  subst u₀
  intro x v w
  have ric : ricciFormAt g x v (JJ x w) = ricciTensorBilin g x v w :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg.1 hg.2 x v w
  have first : g₀.inner x v w = canonicalFundamentalForm g₀ x ![v, JJ x w] := by
    rw [canonicalFundamentalForm_apply g₀ h₀, h₀]
  have last : g.inner x v w = canonicalFundamentalForm g x ![v, JJ x w] := by
    rw [canonicalFundamentalForm_apply g hg.1, hg.1]
  rw [← ric, ← frame, first, last, eq₀, eq, form_add_apply, form_smul_apply, form_add_apply,
    form_add_apply, form_add_apply, form_smul_apply, manifoldDdc_affine_apply new hp (2 * τ) 0 old]
  ring

end MMPCheck.Projective
end
