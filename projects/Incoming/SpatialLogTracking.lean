/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogIncrement
import SpatialShiftVelocity
import SpatialFiniteTracking

/-! # Finite shifted steps with no normalization of the potential -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.PDE.RicciFlow
open ComplexManifold ComplexManifold.PotentialCurrent FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Form₂" => DifferentialForm I G 2
local notation "Sc" => C^∞⟮I, G; ℝ⟯
local notation "J" => canonicalRealTangentJ (E := E) (M := G)

variable [T2Space G] [CompactSpace G]

open private velocity_pos from OriginalPoissonStepsSources

/-- Small steps preserve positivity before the assumed quadratic
estimate is invoked. The error is kept in the same additive class. -/
theorem spatial_log_tracking [Nontrivial E] (θ : Form₂) (l : ℝ) (z : Sc)
    (R : (G → ℝ) → ℝ → Prop) : SpatialLogTracking θ l z R := by
  intro ht pt hc hl hzero hadd control
  obtain ⟨r,C,d,hr,hC,hd,bound⟩ := control
  let P := fun u : Sc => ∀ x, PosAt (spatialMAForm θ u) x
  let D := min d (1 / (1 + C))
  have hD : 0 < D := lt_min hd (by positivity)
  have start : ∃ u, P u ∧ spatialLogMap θ l u = 0 := by
    have eq : spatialMAForm θ 0 = θ := by
      have h0 : manifoldDdc J (0 : Sc) (0 : Sc).contMDiff = 0 :=
        manifoldDdc_const J 0 contMDiff_const
      rw [spatialMAForm, h0, add_zero]
    refine ⟨0, by unfold P; rw [eq]; exact pt, ?_⟩
    funext x
    have h := (twistedGram_posDef ht (pt x)).det_pos
    unfold spatialLogMap volumeRatio
    rw [eq,div_self h.ne',Real.sqrt_one,Real.log_one]
    change 0 - l * 0 = 0
    ring
  refine spatial_finite_tracking P (spatialLogMap θ l) z R r C D hr hC hD hzero hadd start ?_
  intro t htn u hu e he herr s hs
  let Ω := spatialMAForm θ u
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have closed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω spatialMAForm manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc,
      DifferentialForm.exteriorDerivative_sq, zero_add]
  obtain ⟨w, hw, tr⟩ := spatial_shift_velocity Ω ho hu closed l hl z
  obtain ⟨lo, rem⟩ := bound t htn u ho hu e he herr w hw
  have hp := velocity_pos Ω (manifoldDdc J w w.contMDiff) hu hC
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ lo
  obtain ⟨eq,inc⟩ := spatial_log_increment θ l u w z s ht pt hu hp tr
  refine ⟨u + s • w, ?_, ?_⟩
  · unfold P
    rw [eq]
    exact hp
  · rw [funext inc]
    exact rem s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ hp


end MMPCheck.Projective
end
