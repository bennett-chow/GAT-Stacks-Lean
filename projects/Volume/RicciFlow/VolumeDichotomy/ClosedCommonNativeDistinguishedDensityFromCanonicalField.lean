/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCommonNativeDistinguishedDensityFromCharacteristic
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristicProduct
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicConservation
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distinguished age-squared density on the actual native characteristic -/
noncomputable section
open Set Function Filter MeasureTheory Topology TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On the prescribed native common-law trajectories, the canonical physical
field produces the distinguished density identity without a density-scaling premise. -/
abbrev OriginalCanonicalDistinguishedAgeSquaredContract
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) : Prop :=
    let S := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s 4
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A 4
    let J := coveredSpacetimeModel 4
    let c : S.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4) := by
      simpa only [dim] using (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let ord : S.times.OrdConnected :=
      (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let F := coveredDistinguishedPotential S ord A 4 W
    let d := nonterminalDensity ord S.conjugate
    ∀ (emb : (s : S.times) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) =
        (x.val : S.flow.regularPart)) (G : SmoothRiemannianMetric J X)
      (_ : CoveredSpacetime.HasTimeProductMetric G),
      let Z := CoveredSpacetime.characteristic G F
      ∀ (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)))
      (U : (s a : T) → Opens (V (o s))) (y : (s a : T) → U s a → V (o a)),
      (∀ s a (z : U s a),
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
        emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) →
      ∀ (s t a b : T), (a : ℝ) * t = s * b → ∀ z : U s a,
        ((t : ℝ) - s) ^ 2 * d (z.val.val : S.flow.regularPart) =
          ((b : ℝ) - a) ^ 2 * d ((y s a z).val : S.flow.regularPart)

theorem original_common_native_distinguished_age_squared_of_canonical_field
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    P.OriginalCanonicalDistinguishedAgeSquaredContract dim full conc σ K W := by
  unfold OriginalCanonicalDistinguishedAgeSquaredContract
  intro S T o V A X J c ord F d emb point G product Z smooth U y path
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ, _, rfl⟩ _ ⟨η, _, rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      c.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth S ord A 4 c inter_subset_left W
  exact P.original_common_native_distinguished_age_squared_of_characteristic
    dim full conc vanish good σ hσ K W emb point Z smooth
      (fun φ hφ hn p =>
        SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G product
          φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sf p) U y path

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
