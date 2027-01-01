import IndexTheory.Hodge.CollarGluingPlus
import IndexTheory.Geometry.CollarNeckPushDirac

/-!
Recovered from the existing QSP adjoint-collar development in `work/della/claude1015/OM`.

# Reversing the orientation: `Ω⁻(o) = Ω⁺(−o)`

The Hodge stars and `Ω^±` under orientation reversal are LDU's (`Hodge.CollarGluingPlus`:
`metricHodgeStar*_opposite`, `signatureComplex4_plus_opposite`). Here: an isometric,
orientation-preserving neck for `(o_Y, o)` is one for `(−o_Y, −o)` (`IsometricNeckOn.opposite`).
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

section NeckOpposite

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EM) M} {o : ManifoldOrientation 𝓘(ℝ, EM) M 4}
  {V : Set (Y × ℝ)}

/-- **An isometric oriented neck for `(o_Y, o)` is one for `(−o_Y, −o)`.** -/
theorem Collar.IsometricNeckOn.opposite (hc : Collar.IsometricNeckOn c h oY g o V) :
    Collar.IsometricNeckOn c h oY.opposite g o.opposite V where
  iso := hc.iso
  orient p hp hpV := by
    rw [timeFirstOrientation_opposite_orientation, Orientation.map_neg, hc.orient p hp hpV]
    rfl

end NeckOpposite

end IndexTheory
