/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCommonNativeDistinguishedDensityWeight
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

/-- The distinguished age-squared identity on the prescribed native trajectory,
with the density weight discharged by the original characteristic conservation theorem. -/
theorem original_common_native_distinguished_age_squared_of_characteristic
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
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
        (x.val : S.flow.regularPart)) (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)))
      (_ : ∀ (φ : S.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = 4)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1, -gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1, y))) p.2))
      (U : (s a : T) → Opens (V (o s))) (y : (s a : T) → U s a → V (o a)),
      (∀ s a (z : U s a),
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
        emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) →
      ∀ (s t a b : T), (a : ℝ) * t = s * b → ∀ z : U s a,
        ((t : ℝ) - s) ^ 2 * d (z.val.val : S.flow.regularPart) =
          ((b : ℝ) - a) ^ 2 * d ((y s a z).val : S.flow.regularPart) := by
  intro S T o V A X J c ord F d emb point Z smooth chart U y path
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let statement (n : ℕ) : Prop :=
    let Xn := CoveredRegularSpacetime S.flow A n
    let Jn := coveredSpacetimeModel n
    ∀ (cn : S.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n)),
      letI : IsManifold Jn ∞ Xn := CoveredRegularSpacetime.isManifold_of_isHConcentrated cn
      let Fn := coveredDistinguishedPotential S ord A n W
      ∀ (Zn : (x : Xn) → TangentSpace Jn x)
        (_ : ContMDiff Jn Jn.tangent ∞ (fun x => (⟨x, Zn x⟩ : TangentBundle Jn Xn)))
        (_ : ∀ (φ : S.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
          (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
          let e := φ.toCoveredRegularSpacetime hφ hn
          Zn (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) Jn e p
            (1, -gradientFun (φ.metric (p.1 : ℝ)) (fun y => Fn (e (p.1, y))) p.2))
        (x : Xn) (r : ℝ), r ∈ maximalIntegralCurveInterval Zn x →
          d (CoveredRegularSpacetime.nativePoint x).val =
            (Real.sqrt ((0 - CoveredSpacetime.clock (maximalIntegralCurve Zn x r)) /
              (0 - CoveredSpacetime.clock x))) ^ n *
                d (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Zn x r)).val
  have original : statement (Module.finrank ℝ E) := by
    intro cn Fn Zn sn field x r alive
    exact (P.original_maximal_characteristic_conserves_potential_and_scales_density
      full conc vanish good σ hσ K W Zn sn field x r alive).2
  have four : statement 4 := dim ▸ original
  exact P.original_common_native_distinguished_age_squared_weight full σ K emb point Z
    (fun x r hr => four c Z smooth chart x r hr) U y path

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
