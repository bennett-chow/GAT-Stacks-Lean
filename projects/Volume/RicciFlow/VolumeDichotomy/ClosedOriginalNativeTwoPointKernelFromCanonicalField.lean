/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFourDimensionalTwoPointHeatDilation
import RicciFlow.VolumeDichotomy.ClosedTargetCharacteristicTwoPointKernelDilation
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

/-- On the prescribed native trajectories the accepted two-point producer gives the raw
kernel identity. The exact image supplies smooth coverage on the selected presentation. -/
abbrev OriginalCanonicalNativeTwoPointKernelContract
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ℝ) : Prop :=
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
    ∀ (emb : (s : S.times) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) =
        (x.val : S.flow.regularPart)) (G : SmoothRiemannianMetric J X)
      (_ : CoveredSpacetime.HasTimeProductMetric G),
      let Z := CoveredSpacetime.characteristic G F
      ∀ (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)))
      (_ : ∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1)
      (U : (s a : T) → Opens (V (o s))) (y : (s a : T) → U s a → V (o a)),
      (∀ s a (z : U s a),
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
        emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) →
      ∀ (s t a b : T), s < t → (a : ℝ) * t = s * b →
        ∀ (v : V (o t)) (w : V (o b)),
          (b : ℝ) - t ∈ maximalIntegralCurveInterval Z (emb (o t) v) →
          emb (o b) w = maximalIntegralCurve Z (emb (o t) v) ((b : ℝ) - t) →
          ∀ z : U s a,
            S.flow.regularPartHeatKernel (v.val : S.flow.regularPart)
              (z.val.val : S.flow.regularPart) =
            ((a : ℝ) / s) ^ 2 * S.flow.regularPartHeatKernel (w.val : S.flow.regularPart)
              ((y s a z).val : S.flow.regularPart)


def OriginalCanonicalNativeTwoPointKernelAtDimension
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ℝ) (modelDim : ℕ) : Prop :=
    let S := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s modelDim
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A modelDim
    let J := coveredSpacetimeModel modelDim
    let c : S.flow.IsHConcentrated
        (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) :=
      (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let ord : S.times.OrdConnected :=
      (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let F := coveredDistinguishedPotential S ord A modelDim W
    ∀ (emb : (s : S.times) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) =
        (x.val : S.flow.regularPart)) (G : SmoothRiemannianMetric J X)
      (_ : CoveredSpacetime.HasTimeProductMetric G),
      let Z := CoveredSpacetime.characteristic G F
      ∀ (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)))
      (_ : ∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1)
      (U : (s a : T) → Opens (V (o s))) (y : (s a : T) → U s a → V (o a)),
      (∀ s a (z : U s a),
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
        emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) →
      TargetNativeTwoPointKernelDilation S.flow A modelDim T
        (fun s => V (o s)) (fun s => emb (o s)) Z U y

private theorem native_covered_mem_chart_image
    {I : Set ℝ} (M : MetricFlow.{u} I) {α : Type*}
    (C : α → M.RegularChart) (n : ℕ)
    (z : CoveredRegularSpacetime M (range C) n) :
    (CoveredRegularSpacetime.nativePoint z).val ∈ ⋃ i, range (C i).toSpaceTime := by
  obtain ⟨φ, ⟨i, rfl⟩, _hn, p, rfl⟩ :=
    CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  exact mem_iUnion.mpr ⟨i, ⟨(p.2, ⟨p.1, (interior_subset p.1.property).1⟩), rfl⟩⟩

private theorem canonical_native_characteristic_field
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ℝ) :
    let S := P.originalOpenPairs none
    let A := range fun j => (K j).lim
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let c : S.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let ord : S.times.OrdConnected :=
      (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let F := coveredDistinguishedPotential S ord A n W
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ∀ (φ : S.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1, -gradientFun (φ.metric (p.1 : ℝ)) (fun q => F (e (p.1, q))) p.2) := by
  intro S A n X J c ord F G product Z
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ, _, rfl⟩ _ ⟨η, _, rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      c.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth S ord A n c inter_subset_left W
  intro φ hφ hn p
  exact SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G product
    φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sf p

private theorem selected_native_smooth_cover
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (τ : ℕ → ℕ) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full conc τ) :
    let S := P.originalOpenPairs none
    let A := range fun j => (K j).lim
    let n := Module.finrank ℝ E
    TargetNativeSmoothCover S.flow A n (P.originalSelectedSmoothLocus full conc τ) := by
  intro S A n
  have initial : TargetNativeSmoothCover S.flow A n (⋃ i, range (K i).lim.toSpaceTime) :=
    target_native_smooth_cover_of_chart_image_subset S.flow (fun i => (K i).lim) n _
      (fun _ h => h)
  exact (congrArg (TargetNativeSmoothCover S.flow A n) image).mp initial

private theorem native_two_point_kernel_at_finrank
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full conc τ)
    (W : ℝ) :
    P.OriginalCanonicalNativeTwoPointKernelAtDimension full conc σ K W
      (Module.finrank ℝ E) := by
  unfold OriginalCanonicalNativeTwoPointKernelAtDimension
  intro S T o V A X J c ord F emb point G product Z smooth unit U y path
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have field := P.canonical_native_characteristic_field full conc σ K W G product
  have cover := P.selected_native_smooth_cover full conc τ σ K image
  have raw : TargetCharacteristicTwoPointKernelDilation S.flow A (Module.finrank ℝ E) Z :=
    P.original_selected_target_characteristic_two_point_kernel_dilation
      vanish good dim full conc τ monoτ A W cover Z ⟨smooth, unit, field⟩
  exact target_native_two_point_kernel_dilation S.flow A (Module.finrank ℝ E) T
    (fun s => V (o s)) (fun s => emb (o s)) Z U y
    (fun s => s.property.2) (fun s z => point (o s) z) path raw

theorem original_common_native_two_point_kernel_of_canonical_field
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full conc τ)
    (W : ℝ) :
    P.OriginalCanonicalNativeTwoPointKernelContract dim full conc σ K W := by
  have answer : P.OriginalCanonicalNativeTwoPointKernelAtDimension full conc σ K W
      (Module.finrank ℝ E) :=
    P.native_two_point_kernel_at_finrank dim full conc vanish good τ monoτ σ K image W
  exact (congrArg (P.OriginalCanonicalNativeTwoPointKernelAtDimension full conc σ K W) dim).mp
    answer

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
