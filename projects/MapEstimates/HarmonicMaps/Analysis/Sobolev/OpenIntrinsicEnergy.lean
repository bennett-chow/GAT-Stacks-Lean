/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicEnergyDrop
import HarmonicMaps.Geometry.Riemannian.RestrictionDistance
import HarmonicMaps.Analysis.Integration.OpenSource
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

import HarmonicMaps.Analysis.Sobolev.OpenDirectionalEnergy
import HarmonicMaps.Analysis.Sobolev.IntrinsicBallEnergy

/-!
# Original ambient energy integrals for maps on open sources

Only scalar densities are extended by zero in these change-of-variable
identities. The Sobolev map and gradient are never extended.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The energy of a map on an open source equals the literal ambient-ball
integral of its original density, with the same centered ambient distance. -/
theorem regularizedIntrinsicDirichletEnergy_restrictOpen_eq_ambient_integral
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      regularizedIntrinsicDirichletEnergy hu p r =
        r ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in riemannianBallOf g p.val r,
          ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) x *
            max (1 - 2 * (((1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2) /
              r ^ 2)) 0 ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  have hA : MeasurableSet (riemannianBallOf g p.val r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p.val)
      continuous_const).measurableSet
  unfold regularizedIntrinsicDirichletEnergy
  rw [Geometry.Metric.riemannianBallOf_restrictOpen_eq_preimage_of_subset g U p hball]
  congr 1
  rw [← setIntegral_restrictOpen g U hA hball]
  apply setIntegral_congr_fun (hA.preimage continuous_subtype_val.measurable)
  intro x hx
  dsimp only
  rw [Subtype.val_injective.extend_apply,
    Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_mem_ball g U p x hball hx]

/-- The radial directional energy of the same local Sobolev map uses the
ambient squared-distance differential and original volume on the same ball. -/
theorem intrinsicRadialEnergy_restrictOpen_eq_ambient_integral
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U)
    {r R : ℝ} (hrR : r ≤ R) (hball : riemannianBallOf g p.val R ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2)
      (riemannianBallOf g p.val R)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      let f := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2
      intrinsicRadialEnergy hu p r =
        ∫ x in riemannianBallOf g p.val r,
          ((Subtype.val : U → M).extend
            (fun q : U => ∑ a, (mvfderiv I f (q : M)
              (mfderiv I I (Subtype.val : U → M) q ((hu a).weakGrad q))) ^ 2) 0) x
              ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  let f := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2
  let fU := fun x : U =>
    (1 / 2 : ℝ) * (riemannianEDistOf (g.restrictOpen U) p x).toReal ^ 2
  have hsmall : riemannianBallOf g p.val r ⊆ U :=
    (riemannianBallOf_mono g p.val hrR).trans hball
  have hA : MeasurableSet (riemannianBallOf g p.val r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p.val)
      continuous_const).measurableSet
  have hO : IsOpen (riemannianBallOf g p.val R) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p.val) continuous_const
  unfold intrinsicRadialEnergy
  rw [Geometry.Metric.riemannianBallOf_restrictOpen_eq_preimage_of_subset g U p hsmall,
    ← setIntegral_restrictOpen g U hA hsmall]
  apply setIntegral_congr_fun (hA.preimage continuous_subtype_val.measurable)
  intro q hq
  dsimp only
  rw [Subtype.val_injective.extend_apply]
  have hqR : (q : M) ∈ riemannianBallOf g p.val R :=
    riemannianBallOf_mono g p.val hrR hq
  have hnear : fU =ᶠ[𝓝 q] (fun z : U => f (z : M)) := by
    filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds hqR] with z hz
    dsimp only [fU, f]
    rw [Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_mem_ball g U p z hball hz]
  have hD : mvfderiv I fU q = mvfderiv I (fun z : U => f (z : M)) q := by
    unfold mvfderiv
    rw [hnear.mfderiv_eq, hnear.eq_of_nhds]
    rfl
  apply Finset.sum_congr rfl
  intro a _
  change (mvfderiv I fU q ((hu a).weakGrad q)) ^ 2 = _
  rw [hD, mfderiv_subtype_val_apply]
  exact congrArg (fun t : ℝ => t ^ 2) (mvfderiv_restrictOpen U f q _
    ((hf.contMDiffAt (hO.mem_nhds hqR)).mdifferentiableAt (by simp)))

/-- The ambient radial-gradient direction gives exactly the original local
map's radial energy, with the ambient ball and volume unchanged. -/
theorem integral_gradient_direction_restrictOpen_eq_intrinsicRadialEnergy
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U)
    {r R : ℝ} (hrR : r ≤ R) (hball : riemannianBallOf g p.val R ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2)
      (riemannianBallOf g p.val R)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      let f := fun x => (1 / 2 : ℝ) * (riemannianEDistOf g p.val x).toReal ^ 2
      (∫ x in riemannianBallOf g p.val r, ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu
          (restrictOpenTangentField U (gradFun g f))) 0) x
            ∂riemannianVolumeMeasure I M g) = intrinsicRadialEnergy hu p r := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  rw [intrinsicRadialEnergy_restrictOpen_eq_ambient_integral g U p hrR hball hf hu]
  congr 1
  apply congrArg (fun f : U → ℝ => (Subtype.val : U → M).extend f 0)
  funext q
  rw [weakIntrinsicDirectionalEnergyDensity_restrictOpen]
  apply Finset.sum_congr rfl
  intro a _
  rw [g.symm, gradFun_metricDual_mvfderiv]



/-- The doubled cutoff controls the original ambient-ball energy of a map
on an open source, with the same dimensional factor as the intrinsic estimate. -/
theorem scaled_energy_ball_restrictOpen_le_correctedIntrinsicDirichletEnergy_double
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U)
    (K : ℝ) {r : ℝ} (hr : 0 < r) (hball : riemannianBallOf g p.val r ⊆ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      r ^ (2 - (Module.finrank ℝ E : ℝ)) *
        (∫ x in riemannianBallOf g p.val r,
          ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) x
            ∂riemannianVolumeMeasure I M g) ≤
        (4 / 3 : ℝ) * 2 ^ ((Module.finrank ℝ E : ℝ) - 2) *
          correctedIntrinsicDirichletEnergy hu p K (2 * r) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  have hh := scaled_energy_ball_le_correctedIntrinsicDirichletEnergy_double hu p K hr
  rw [Geometry.Metric.riemannianBallOf_restrictOpen_eq_preimage_of_subset g U p hball] at hh
  have hA : MeasurableSet (riemannianBallOf g p.val r) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p.val)
      continuous_const).measurableSet
  have heq := setIntegral_restrictOpen g U hA hball
    ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0)
  simp only [Subtype.val_injective.extend_apply] at heq
  rwa [heq] at hh


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
