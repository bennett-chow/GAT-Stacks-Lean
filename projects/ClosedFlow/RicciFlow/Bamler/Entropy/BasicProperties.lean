/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SmallTimeAllDimensions
import RicciFlow.Bamler.Entropy.PointedDissipation
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Basic pointed Nash properties on the original time domain

Bamler I, arXiv:2008.07093v3, Proposition 5.2. One actual original-domain
kernel supplies every clause on every admitted closed slab. The closed-slab
solution and its regularity are constructed from the actual Ricci equation.
The zero-scale value is an explicit extension, not a diagonal-kernel claim.
Ordinary derivatives are interior; the earliest source face has within
 derivatives. The two-scale formula retains positive dimension and positive
scales, and produces its logarithm domain from the scalar geometry.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The complete positive-dimensional Proposition 5.2 output for the same
actual metric, kernel, pole and source interval. The dissipation is the
existing intrinsic Ricci--Hessian square with the original source volume.
This structure is produced from geometry, never supplied as a premise. -/
structure PointedNashBasicProperties (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a T : ℝ) (x : M) : Prop where
  /-- Continuity of the explicit extension through scale zero and the oldest source. -/
  continuous : ContinuousOn (Function.update
    (fun τ => pointedNashEntropy g K (T - τ) T x) 0 0) (Icc 0 (T - a))
  /-- The source defines the zero-scale value to be zero. -/
  zero : Function.update (fun τ => pointedNashEntropy g K (T - τ) T x) 0 0 0 = 0
  /-- The first scale derivative equals the actual Perelman W, including the oldest face. -/
  first_within : ∀ τ ∈ Ioc 0 (T - a),
    HasDerivWithinAt (fun r => r * pointedNashEntropy g K (T - r) T x)
      (densityWEntropy (g (T - τ)) τ (fun y => K x T y (T - τ)))
      (Ioc 0 (T - a)) τ
  /-- Both actual entropy signs, with the stronger W to Nash comparison. -/
  signs : ∀ τ ∈ Ioc 0 (T - a),
    densityWEntropy (g (T - τ)) τ (fun y => K x T y (T - τ)) ≤
      pointedNashEntropy g K (T - τ) T x ∧ pointedNashEntropy g K (T - τ) T x ≤ 0
  /-- The second within derivative is exactly the negative Ricci--Hessian square. -/
  second_within : ∀ τ ∈ Ioc 0 (T - a),
    HasDerivWithinAt (fun r => derivWithin
      (fun q => q * pointedNashEntropy g K (T - q) T x) (Ioc 0 (T - a)) r)
      (-pointedDissipation g K T x τ) (Ioc 0 (T - a)) τ ∧
        -pointedDissipation g K T x τ ≤ 0
  /-- The scalar lower bound is at the actual source slice; its sign is unrestricted. -/
  slope_within : ∀ τ ∈ Ioc 0 (T - a), ∀ Rmin : ℝ,
    (∀ y, Rmin ≤ metricScalarAt (g (T - τ)) y) →
      Rmin - (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
        derivWithin (fun r => pointedNashEntropy g K (T - r) T x)
          (Ioc 0 (T - a)) τ ∧
      derivWithin (fun r => pointedNashEntropy g K (T - r) T x) (Ioc 0 (T - a)) τ ≤ 0
  /-- The ordinary first derivative is asserted only at interior scales. -/
  first : ∀ τ ∈ Ioo 0 (T - a),
    HasDerivAt (fun r => r * pointedNashEntropy g K (T - r) T x)
      (densityWEntropy (g (T - τ)) τ (fun y => K x T y (T - τ))) τ
  /-- The ordinary second derivative, with both derivative operators ordinary. -/
  second : ∀ τ ∈ Ioo 0 (T - a),
    HasDerivAt (fun r => deriv (fun q => q * pointedNashEntropy g K (T - q) T x) r)
      (-pointedDissipation g K T x τ) τ ∧ -pointedDissipation g K T x τ ≤ 0
  /-- Both ordinary Nash slope bounds at interior scales. -/
  slope : ∀ τ ∈ Ioo 0 (T - a), ∀ Rmin : ℝ,
    (∀ y, Rmin ≤ metricScalarAt (g (T - τ)) y) →
      Rmin - (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
        deriv (fun r => pointedNashEntropy g K (T - r) T x) τ ∧
      deriv (fun r => pointedNashEntropy g K (T - r) T x) τ ≤ 0
  /-- The literal source two-scale bound, including equal scales and oldest source,
  with the logarithm argument's positivity proved rather than assumed. -/
  two_scale : ∀ τ₁ τ₂ Rmin : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ T - a →
    (∀ s ∈ Icc (T - τ₂) (T - τ₁), ∀ y, Rmin ≤ metricScalarAt (g s) y) →
      0 < τ₂ / τ₁ * (1 - (2 * Rmin / (Module.finrank ℝ E : ℝ)) * (τ₂ - τ₁)) ∧
      pointedNashEntropy g K (T - τ₁) T x - (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (τ₂ / τ₁ *
          (1 - (2 * Rmin / (Module.finrank ℝ E : ℝ)) * (τ₂ - τ₁))) ≤
        pointedNashEntropy g K (T - τ₂) T x ∧
      pointedNashEntropy g K (T - τ₂) T x ≤ pointedNashEntropy g K (T - τ₁) T x

variable [NeZero (Module.finrank ℝ E)]

/-- Raw Ricci geometry produces all Proposition 5.2 clauses for a supplied
actual full original-domain kernel. No solution certificate, regular-time
identification, energy estimate, or entropy sign is an input. -/
theorem pointedNashBasicProperties_on_interval
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {a T : ℝ}
    (haT : a < T) (hwindow : Icc a T ⊆ J) (x : M) :
    PointedNashBasicProperties g K a T x := by
  classical
  let D := RealTimeInterval.closed a T haT.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc haT (fun _ h => h)
  have hk : IsEvolvingHeatKernel S.family.metric a T K := hK a T haT hwindow
  have hg : MetricFamilyLocallySmoothOn S.family.metric a T :=
    hflow.metric_local_extension.mono hwindow
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hfirst (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) :=
    scale_pointedNashEntropy_hasDerivWithinAt S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hτ x
  have hsecond (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) :
      HasDerivWithinAt (fun r => derivWithin
        (fun q => q * pointedNashEntropy g K (T - q) T x) (Ioc 0 (T - a)) r)
        (-pointedDissipation g K T x τ) (Ioc 0 (T - a)) τ := by
    have hh := scale_pointedNashEntropy_second_hasDerivWithinAt S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hτ x
    dsimp only at hh
    simpa only [hessianSec_eq_hessTensorAt, pointedDissipation, neg_mul] using! hh
  have hnonpos (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) :
      -pointedDissipation g K T x τ ≤ 0 :=
    neg_nonpos.mpr (pointedDissipation_nonneg hk le_rfl hτ x)
  have hslope (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) (Rmin : ℝ)
      (hR : ∀ y, Rmin ≤ metricScalarAt (g (T - τ)) y) :
      Rmin - (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
        derivWithin (fun r => pointedNashEntropy g K (T - r) T x) (Ioc 0 (T - a)) τ ∧
      derivWithin (fun r => pointedNashEntropy g K (T - r) T x) (Ioc 0 (T - a)) τ ≤ 0 :=
    ⟨le_pointedNashEntropy_derivWithin S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hτ x hR,
      pointedNashEntropy_derivWithin_nonpos S hS hk hg le_rfl
        (fun _ h => h) (fun _ h => h) hτ x⟩
  refine ⟨continuousOn_update_pointedNashEntropy_all_dimensions hk hg ⟨haT, le_rfl⟩ x,
    Function.update_self .., hfirst, ?_, fun τ hτ => ⟨hsecond τ hτ, hnonpos τ hτ⟩,
    hslope, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact ⟨pointedWEntropy_le_nashEntropy S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hτ x,
      pointedNashEntropy_nonpos S hS hk hg le_rfl (fun _ h => h) (fun _ h => h) hτ x⟩
  · intro τ hτ
    exact (hfirst τ ⟨hτ.1, hτ.2.le⟩).hasDerivAt (Ioc_mem_nhds hτ.1 hτ.2)
  · intro τ hτ
    refine ⟨?_, hnonpos τ ⟨hτ.1, hτ.2.le⟩⟩
    apply ((hsecond τ ⟨hτ.1, hτ.2.le⟩).hasDerivAt
      (Ioc_mem_nhds hτ.1 hτ.2)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
    exact (derivWithin_of_mem_nhds (Ioc_mem_nhds hr.1 hr.2)).symm
  · intro τ hτ Rmin hR
    simpa only [derivWithin_of_mem_nhds (Ioc_mem_nhds hτ.1 hτ.2)] using
      hslope τ ⟨hτ.1, hτ.2.le⟩ Rmin hR
  · intro τ₁ τ₂ Rmin hτ₁ hτ₁₂ hτ₂ hR
    exact pointedNashEntropy_two_scale S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hn hτ₁ hτ₁₂ hτ₂ x
      (hR (T - τ₂) ⟨le_rfl, sub_le_sub_left hτ₁₂ T⟩)

/-- The closed-scale suite also includes a zero-duration source interval.
Only the defined zero value and singleton continuity remain at that face;
no positive-scale derivative or logarithmic assertion is totalized there. -/
theorem pointedNashBasicProperties_on_interval_closed
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {a T : ℝ}
    (haT : a ≤ T) (hwindow : Icc a T ⊆ J) (x : M) :
    PointedNashBasicProperties g K a T x := by
  rcases haT.eq_or_lt with h | h
  · subst T
    refine ⟨?_, Function.update_self .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [sub_self, Icc_self] using
        (continuousOn_singleton (f := Function.update
          (fun τ => pointedNashEntropy g K (a - τ) a x) 0 0) (a := 0))
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ hτ
      exfalso
      linarith [hτ.1, hτ.2]
    · intro τ₁ τ₂ _ hτ₁ hτ₁₂ hτ₂
      exfalso
      linarith
  · exact pointedNashBasicProperties_on_interval hflow hK h hwindow x

/-- Actual compact connected Ricci geometry constructs one canonical kernel
on the entire original interval before all slabs, poles, scales and scalar
bounds. All Proposition 5.2 clauses are then returned for that identical K. -/
theorem canonical_pointedNashBasicProperties [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    let K := intervalHeatKernel g hJ hflow.metric_local_extension
    IsEvolvingHeatKernelOn g J K ∧
      ∀ a T : ℝ, a ≤ T → Icc a T ⊆ J → ∀ x : M,
        PointedNashBasicProperties g K a T x := by
  dsimp only
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hflow.metric_local_extension
  exact ⟨hK, fun _ _ haT hwindow x =>
    pointedNashBasicProperties_on_interval_closed hflow hK haT hwindow x⟩

end RicciFlow.Bamler.Entropy
