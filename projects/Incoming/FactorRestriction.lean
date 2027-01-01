/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import FactorPositive

/-! # Construct component charts from local factorizations and rank drop -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] [CompactSpace G] [T2Space G] in
private lemma restrict_derivative {n : ℕ} (Ω : TopologicalSpace.Opens G)
    (ψ : Model n → G) (f : Model n → Ω) (x : Model n)
    (he : (Subtype.val : Ω → G) ∘ f =ᶠ[𝓝 x] ψ)
    (hd : MDifferentiableAt 𝓘(ℂ, Model n) 𝓘(ℂ, E) ψ x) :
    MDifferentiableAt 𝓘(ℂ, Model n) 𝓘(ℂ, E) f x ∧
    ∀ v, mfderiv 𝓘(ℝ, Model n) I ψ x v = mfderiv 𝓘(ℝ, Model n) I f x v := by
  have hc : MDifferentiableAt 𝓘(ℂ, Model n) 𝓘(ℂ, E) f x := by
    have iff : MDifferentiableWithinAt 𝓘(ℂ, Model n) 𝓘(ℂ, E)
        ((Subtype.val : Ω → G) ∘ f) univ x ↔
        MDifferentiableWithinAt 𝓘(ℂ, Model n) 𝓘(ℂ, E) f univ x :=
      ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
    rw [mdifferentiableWithinAt_univ, mdifferentiableWithinAt_univ] at iff
    exact iff.mp (hd.congr_of_eventuallyEq he)
  have hder := mfderiv_comp x
    (contMDiff_subtype_val («I» := I) (U := Ω) (n := ∞) (f x) |>.mdifferentiableAt
      (by decide)) (ComplexManifold.mdifferentiableAt_real_of_complex hc)
  rw [he.mfderiv_eq] at hder
  exact ⟨hc, fun v => (DFunLike.congr_fun hder v).trans (mfderiv_subtype_val_apply Ω (f x) _)⟩

omit [CompactSpace G] in
/-- The inverse chart is only lifted on the positive open. The
unrestricted tensors still control all axes, including deleted ones. -/
theorem factor_restriction {d : ℕ} (Ω : TopologicalSpace.Opens G)
    (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (ψ : Model (d + 2) → G) (f : Model (d + 2) → Ω) (x : Model (d + 2))
    (he : (Subtype.val : Ω → G) ∘ f =ᶠ[𝓝 x] ψ)
    (hd : MDifferentiableAt 𝓘(ℂ, Model (d + 2)) 𝓘(ℂ, E) ψ x) :
    let e := mfderiv 𝓘(ℝ, Model (d + 2)) I f x
    let e₀ := mfderiv 𝓘(ℝ, Model (d + 2)) I ψ x
    MDifferentiableAt 𝓘(ℂ, Model (d + 2)) 𝓘(ℂ, E) f x ∧
    (∀ v w, h.inner (ψ x) (e₀ v) (e₀ w) = (h.restrictOpen Ω).inner (f x) (e v) (e w)) ∧
    (∀ v w, nativeDiscChartField A ψ x v w =
      pullback (Subtype.val : Ω → G) contMDiff_subtype_val A (f x) ![e v, J (f x) (e w)]) := by
  intro e e₀
  obtain ⟨hf, der⟩ := restrict_derivative Ω ψ f x he hd
  have hp : (f x).val = ψ x := he.self_of_nhds
  refine ⟨hf, ?_, ?_⟩
  · intro v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    unfold e₀
    rw [der v, der w, hp]
  · intro v w
    refine Eq.trans (A.twistedBilinear_apply J (ψ x) (e₀ v) (e₀ w)) ?_
    have pair (u z : TangentSpace I (f x)) :
        pullback (Subtype.val : Ω → G) contMDiff_subtype_val A (f x) ![u, z] =
          A (f x).val ![u, z] := by
      simp only [DifferentialForm.pullback_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        mfderiv_subtype_val_apply]
      rfl
    rw [pair, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
    unfold e₀
    rw [der v, der w, hp]

end MMPCheck.Projective
end
