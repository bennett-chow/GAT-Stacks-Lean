import Continuation.SignatureRadialRecursion.RadialAlong
import Continuation.SignatureFirstCoefficient.VariableTransport
import Continuation.DiracParallelInput.ParallelFamily

/-! # Variable inputs in the canonical radial alternating transport -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def radialMap (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ) :
    (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) := by
  classical
  exact if hy : y ∈ radialTransportSectionDomain g p then
    ContinuousAlternatingMap.compContinuousLinearMapCLM (radialTransportInverseAt g p y hy)
  else 0

private theorem radialMap_apply (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ)
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialMap g p y k a = radialTransportAlternatingSection g p a y := by
  classical
  unfold radialMap radialTransportAlternatingSection
  split <;> rfl

/-- A differentiable input curve gives a differentiable transported form on the
closed radial segment, including its endpoint germs. -/
theorem radialTransportAlternatingSection_mdifferentiableWithinAt_variable
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {k : ℕ} {a : ℝ → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun s => (⟨expMap g p (s • v),
        radialTransportAlternatingSection g p (a s) (expMap g p (s • v))⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0 : ℝ) 1) t := by
  have h := CovariantDerivative.mdifferentiableWithinAt_linear_family_apply
    (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
    (γ := fun s => expMap g p (s • v))
    (T := fun s => radialMap g p (expMap g p (s • v)) k)
    (fun b => by simpa only [radialMap_apply] using
      radialTransportAlternatingSection_mdifferentiableOn_radial g p hv b t ht) ha
  simpa only [radialMap_apply] using h

/-- A varying form in the fixed center fiber differentiates through canonical
radial transport. The derivative is taken within the full closed radial segment. -/
theorem radialTransportAlternatingSection_derivAlongWithin_variable
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {k : ℕ} {a : ℝ → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : DifferentiableWithinAt ℝ a (Icc (0 : ℝ) 1) t) :
    ((LeviCivita g).alternating k).derivAlongWithin
      (fun s => expMap g p (s • v))
      (fun s => radialTransportAlternatingSection g p (a s) (expMap g p (s • v)))
      (Icc (0 : ℝ) 1) t =
      radialTransportAlternatingSection g p (derivWithin a (Icc (0 : ℝ) 1) t)
        (expMap g p (t • v)) := by
  have h := ((LeviCivita g).alternating k).derivAlongWithin_parallel_family_apply
    (T := fun s => radialMap g p (expMap g p (s • v)) k)
    (fun b => by simpa only [radialMap_apply] using
      radialTransportAlternatingSection_mdifferentiableOn_radial g p hv b t ht)
    (fun b => by simpa only [radialMap_apply] using
      radialTransportAlternatingSection_derivAlongWithin_radial g p hv b ht) ha
  simpa only [radialMap_apply] using h

end DifferentialGeometry.Geometry.Riemannian.Variation
