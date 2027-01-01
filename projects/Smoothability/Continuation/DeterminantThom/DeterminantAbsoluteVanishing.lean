import Continuation.DeterminantThom.NamedChernVanishing

/-! The actual determinant total space deforms to its global unit section.
Every relative integral class therefore has zero image in absolute cohomology. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology

namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Send each actual determinant vector to the genuine unit in the same fiber. -/
def determinantUnitProjection :
    C((spinCCocycle c).determinantCore.TotalSpace,
      ↥(DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))) :=
  (determinantPuncturedUnit c).comp
    ⟨fun p => p.proj, FiberBundle.continuous_proj ℂ _⟩

/-- A jointly continuous deformation from every vector to the original unit in its fiber. -/
def determinantTotalUnitHomotopy :
    (ContinuousMap.id (spinCCocycle c).determinantCore.TotalSpace).Homotopy
      ((singularSubspaceInclusion
        (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))).comp
        (determinantUnitProjection c)) where
  toFun p := ⟨p.2.proj, (1 - ((p.1 : ℝ) : ℂ)) * (show ℂ from p.2.snd) + ((p.1 : ℝ) : ℂ)⟩
  continuous_toFun := by
    apply continuous_determinant_mk c
    · exact (FiberBundle.continuous_proj ℂ _).comp continuous_snd
    · have ht : Continuous (fun p : unitInterval × (spinCCocycle c).determinantCore.TotalSpace =>
          ((p.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      exact ((continuous_const.sub ht).mul
        ((continuous_determinant_scalar c).comp continuous_snd)).add ht
  map_zero_left p := by
    let z : ℂ := p.snd
    have hz : (1 - (0 : ℂ)) * z + 0 = z := by simp
    exact congrArg (fun z : ℂ =>
      (⟨p.proj, z⟩ : (spinCCocycle c).determinantCore.TotalSpace)) hz
  map_one_left p := by
    let z : ℂ := p.snd
    have hz : (1 - (1 : ℂ)) * z + 1 = 1 := by simp
    exact congrArg (fun z : ℂ =>
      (⟨p.proj, z⟩ : (spinCCocycle c).determinantCore.TotalSpace)) hz

/-- The deformation retains the actual base point throughout. -/
theorem determinantTotalUnitHomotopy_proj (t : unitInterval)
    (p : (spinCCocycle c).determinantCore.TotalSpace) :
    (determinantTotalUnitHomotopy c (t, p)).proj = p.proj := rfl

/-- Forgetting relative support kills every actual determinant relative class, in every degree. -/
theorem determinant_relativeToAbsolute_eq_zero (n : ℕ)
    (τ : integralRelativeCohomology n
      (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))) :
    integralRelativeToAbsoluteCohomology n
      (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c)) τ = 0 := by
  have h := integralRelativeToAbsolute_pullback_zero_of_homotopic n
    (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))
    (ContinuousMap.id _) (determinantUnitProjection c) ⟨determinantTotalUnitHomotopy c⟩ τ
  simpa only [integralSingularCohomologyMap_id, LinearMap.id_apply] using h

end Smoothability.SpinSpinCCompatibility
