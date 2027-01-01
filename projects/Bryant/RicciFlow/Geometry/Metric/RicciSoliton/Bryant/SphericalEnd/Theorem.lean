/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NearbyRoundSliceDetection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NormalizedRoundEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.SmoothCaseReduction

/-! # The unquotiented four-dimensional spherical-end theorem

The hypothesis specifies a finite-time closed-flow singularity model and one tangent
whose negative-time slice distances agree with the standard shrinking round cylinder.
The statement does not require any a priori curvature sign. The source setting and
the geometric end conclusions follow Bamler–Chow–Deng–Ma–Zhang, *Four-dimensional
steady gradient Ricci solitons with 3-cylindrical tangent flows at infinity*,
Definition 1.1, Theorem 1.3 and Proposition 3.8 (arXiv:2102.04649v2), and Michael B. Law,
*On steady and expanding Ricci solitons with asymptotic symmetries*, §2.1 (arXiv:2505.20576v4).
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Every blowdown at the given pole admits the full measured round flow law.
The seed carries only metric markings at its negative times. -/
theorem SmoothCylindricalModel.measured_round_tangents (H : SmoothCylindricalModel g f)
    {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hB : IsFiniteTimeBlowupPair S.flow P) (hdom : Iio (0 : ℝ) ⊆ P.times)
    (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (s : P.times) (q : P.flow.Slice s) (Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (ht : P.IsTangentFlowAtInfinity s q Q₀) (hr : HasRoundThreeCylinderSlices Q₀) :
    ∀ Q, P.IsTangentFlowAtInfinity s q Q →
      ∃ V, IsRoundShrinkingCylinder V ∧ Nonempty (Q.AEIsometry V) :=
  measured_round_tangents_of_supported_slice_detection g f S P hB hdom e he
    (H.detectsRoundTangentSlice_of_closed_source hB hdom e he) s q Q₀ ht hr

/-- The actual steady metric admits overlapping whole-link cylindrical necks at infinity. -/
theorem SmoothCylindricalModel.overlapping_spherical_centers (H : SmoothCylindricalModel g f) :
    Nonempty (OverlappingMarkedCenterLimits g) := by
  obtain ⟨P,⟨S,hB⟩,⟨s,q,Q,ht,hr⟩,hdom,e,he⟩ := H.limits
  let b : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let x := (e b).symm q
  apply H.overlapping_marked_limits_of_round_blowdowns hB hdom e he b x
  have hx : e b x = q := (e b).apply_symm_apply q
  intro V hV
  rw [hx] at hV
  exact H.measured_round_tangents hB hdom e he s q Q ht hr V hV

/-- The spherical-end input for smooth Bryant rigidity is supplied by the original
closed-flow source and its one spherical tangent. -/
def smoothSphericalEndInput (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) :
    SmoothSphericalEndInput g f :=
  .ofOverlappingMarkedCenterLimits fun H => H.overlapping_spherical_centers

/-- The potential attains its minimum. After Hamilton normalization, a single
normal-flow chart has smooth round angular limit at every order, the scalar leading
constant 3/2, all covariant curvature estimates, and potential-to-distance ratio one. -/
theorem SmoothCylindricalModel.sphericalEnd (H : SmoothCylindricalModel g f) :
    ∃ (p : M) (c : ℝ) (hc : 0 < c), (∀ x, f p ≤ f x) ∧ (∀ x, hamiltonEnergy g f x = c) ∧
      let h := scaleMetric c hc g
      let F := f - ContMDiffMap.const (f p)
      NormalizedSmoothSoliton h F ∧ ∃ D : NormalEndChart h F, D.IntrinsicRoundLimit ∧
        IntrinsicSphericalEndEstimates D ∧ ∀ o : M,
          let d := fun x => (riemannianEDistOf h o x).toReal
          Tendsto (fun x => F x / d x) (comap d atTop) (𝓝 1) :=
  H.exists_normalized_round_end_of_spatial_limits (smoothSphericalEndInput g f)
    (H.overlapping_spherical_centers.some.spatial_limits H)

end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The isolated-orbifold spherical-end theorem for an ordinary spherical link. -/
theorem CylindricalModel.sphericalEnd (H : CylindricalModel g f) :
    Nonempty (SphericalEndInput g f) :=
  H.sphericalEnd_of_smooth_case fun _ _ _ _ _ _ h b _ => ⟨smoothSphericalEndInput h b⟩

end BryantOrbifold
