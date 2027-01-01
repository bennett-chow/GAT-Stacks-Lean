/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarMargin

/-! # The fixed and switching scalar reaction gaps in the signed multiplier estimate -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the same exterior threshold the scalar branch contributes a fixed negative gap
where b/w ≥ t, and a negative multiple of b throughout the switching region b ≥ aδ/2.
Both constants in these conclusions are independent of t and δ. -/
theorem original_signed_scalar_switch_gaps_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ m : ℝ, 0 < m ∧ ∀ t δ : ℝ, 0 < t → 0 < δ → ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
      v 0 = potentialUnitNormal g f x →
      (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) →
      pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ →
      μ 1 ≤ μ 2 → μ 2 ≤ μ 0 →
      let a := metricScalarAt g x / 2
      let w := μ 0
      let b := μ 1 + μ 2
      (t ≤ b / w → calibrationOperator g f (halfScalarWeight g) x ≤ -(m^2*t)) ∧
        (a*δ/2 ≤ b → calibrationOperator g f (halfScalarWeight g) x ≤ -m*b) := by
  obtain ⟨m,hm,hmargin⟩ := original_signed_scalar_margin_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨m,hm,?_⟩
  intro t δ ht hδ
  let β := min (t*m) (m*δ/2)
  obtain ⟨F,hF,hgeom⟩ := hmargin β (lt_min (by positivity) (by positivity))
  refine ⟨F,hF,?_⟩
  intro x hx hS v μ hν hON hd hu hz a w b
  obtain ⟨ha,hw,hb⟩ := hgeom x hx hS v μ hν hON hd hu hz
  change m ≤ a at ha
  change m ≤ w at hw
  change β ≤ b → calibrationOperator g f (halfScalarWeight g) x ≤ -m*b at hb
  constructor
  · intro hr
    have hwb := (le_div_iff₀ (hm.trans_le hw)).mp hr
    have hmb := (mul_le_mul_of_nonneg_left hw ht.le).trans hwb
    apply (hb ((min_le_left _ _).trans hmb)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hmb hm.le]
  · intro hr
    apply hb
    apply (min_le_right _ _).trans
    linarith only [mul_le_mul_of_nonneg_right ha hδ.le,hr]

end RicciFlow.VolumeDichotomy
