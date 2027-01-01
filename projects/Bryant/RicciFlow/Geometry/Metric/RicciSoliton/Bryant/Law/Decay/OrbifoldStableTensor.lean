/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.StableTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Orbifold
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldReduction

/-! # Law's weighted estimate for a global orbifold tensor

An exterior representative of the given tensor determines its common Ricci
coefficient. The weighted integral uses the orbifold volume on the entire space.
-/

noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint BryantLaw
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
local notation "L∞" => comap (norm : V → ℝ) atTop

/-- The same Ricci coefficient gives the exponential estimate on the regular
spherical end and the global weighted square integral on the isolated orbifold. -/
theorem SphericalExterior.stable_tensor_weighted_modulo_ricci (E : SphericalExterior g f)
    (hs : SolitonEquations g f) (hp : IsProperMap (f : X → ℝ))
    (H : TensorField A) (U : E.exterior.TensorRepresentative H)
    (hU : SteadyStabilityEquation E.exterior.metric (-E.exterior.potential) U.field)
    (hsym : ∀ y v w, U.field y (vec2 (I := model) v w) = U.field y (vec2 (I := model) w v))
    {B : ℝ} (hB : 0 ≤ B) (hdec : ∀ᶠ x in L∞,
      √(normSq0S E.exterior.metric (E.chart.chart x) 2 (U.field (E.chart.chart x))) ≤
        B * ‖x‖ ^ (-(1 / 2 : ℝ))) :
    ∃ c : ℝ, Integrable (fun x => Real.exp (f x) * (H.corrected g c).normSq g x) g.volume ∧
      ∀ᶠ n : ℕ in atTop, ∃ D > 0, ∀ᶠ y in comap (E.exterior.potential : E.Space → ℝ) atTop,
        E.exterior.potential y ^ (n + 2) *
          normSq0S E.exterior.metric y 2 ((U.corrected c).field y) ≤
            D * Real.exp (-E.exterior.potential y) := by
  have hE := E.exterior.soliton hs
  obtain ⟨c,hc⟩ := stable_tensor_rapid_decay_modulo_ricci E.chart hE E.estimates.curvature
    E.estimates.uniform_round E.estimates.angular_jets E.estimates.scalar_leading U.field hU hsym
    hB hdec
  have hV := steadyStabilityEquation_correctedStrain hE.soliton hU c
  obtain ⟨D,hD,hvol⟩ := E.estimates.volume_growth
  exact ⟨c,E.exterior.integrable_stable_tensor_of_rapid_decay hs hp E.chart E.estimates.curvature
    _ (U.corrected c) hV hD hvol hc,
    E.chart.exponential_estimate_of_rapid_decay hE E.estimates.curvature _ hV hc⟩

end BryantOrbifold
