/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import VanishingIntersection
import PatchDensity

/-! # Zero exceptional intersection by logarithmic regularization -/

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
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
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
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open ComplexManifold.NativeMixedPowerExpansion
open ComplexManifold.LocalPotentialEnergyConvergence
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

omit [CompactSpace G] in
private theorem wedge_restrict {d : ℕ} (b : Module.Basis (Fin ((d + 1) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A R : Form E G 2)
    (Ω : TopologicalSpace.Opens G) (x : Ω) :
    wedgeDensity b h A R x.val =
      wedgeDensity b (h.restrictOpen Ω)
        (pullback (Subtype.val : Ω → G) contMDiff_subtype_val A)
        (pullback (Subtype.val : Ω → G) contMDiff_subtype_val R) x := by
  unfold wedgeDensity
  rw [formWedgePow_pullback_subtypeVal, ← DifferentialForm.pullback_wedge,
    castForm_pullback_subtypeVal, formDensity_pullback_subtypeVal]

omit [CompactSpace G] in
private theorem reference_restrict {n : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (Ω : TopologicalSpace.Opens G) (x : Ω) :
    referenceDensity b h x.val = referenceDensity b (h.restrictOpen Ω) x := by
  unfold referenceDensity
  rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
    formWedgePow_pullback_subtypeVal, castForm_pullback_subtypeVal,
    formDensity_pullback_subtypeVal]

/-- The adapted rank drop removes the fixed intersection. The proof
uses a compact Stokes identity before taking limits in the reference
measure. Neither side requires an integral over a singular fiber. -/
theorem exceptional_intersection {d : ℕ} (b : Module.Basis (Fin ((d + 2) * 2)) ℝ E)
    (h : SmoothRiemannianMetric I G) (A χ : Form E G 2) (t : Sc)
    (Ω : TopologicalSpace.Opens G) (L : C^∞⟮I, Ω; ℝ⟯) :
    ExceptionalIntersection b h A χ t Ω L := by
  unfold ExceptionalIntersection
  intro H Θ hb hh ha pos ht ae he hd ι _ V cover data
  have hΘ : IsClosedReal11 Θ := by
    refine ⟨?_, pos.1⟩
    unfold Θ
    rw [← DifferentialForm.exteriorDerivative_pullback, ha.1]
    ext y v
    simp [DifferentialForm.pullback_apply]
  obtain ⟨K, bound⟩ := patch_density b hb L H (kahler_open h hh Ω) Θ hΘ V cover data
  let F := fun x => |wedgeDensity (d := d + 1) b h A χ x| + K * |referenceDensity b h x|
  have cont : Continuous F :=
    (continuous_formDensity h b _).abs.add
      (continuous_const.mul (continuous_formDensity h b _).abs)
  let : IsFiniteMeasure (vol h) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  refine vanishing_intersection (d := d + 1) b h A χ t ha.1 ht F
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro δ hδ f hf
  let f' : C^∞⟮I, Ω; ℝ⟯ := ⟨f ∘ Subtype.val, f.contMDiff.comp contMDiff_subtype_val⟩
  have eq (x : Ω) : f' x = Real.log (δ + Real.exp (1 - L x)) := by
    rw [← he]
    exact hf x.val
  filter_upwards [ae] with p hp
  let x : Ω := ⟨p, hp⟩
  have ep : t p = Real.exp (1 - L x) := he x
  refine ⟨ep.symm ▸ Real.exp_pos _, ?_⟩
  unfold F
  rw [ep, wedge_restrict (d := d + 1) b h A _ Ω x,
    DifferentialForm.pullback_add, manifoldDdc_pullback_subtypeVal, hd,
    wedge_restrict (d := d + 1) b h A χ Ω x, hd, reference_restrict b h Ω x]
  exact bound δ hδ f' eq x

end MMPCheck.Projective
end
