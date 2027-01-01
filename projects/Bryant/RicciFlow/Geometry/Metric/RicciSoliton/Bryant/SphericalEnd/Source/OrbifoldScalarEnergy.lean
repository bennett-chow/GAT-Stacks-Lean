/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarMoment

/-! # The intrinsic scalar, Ricci dissipation and physical scalar decay on an orbifold -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Topology
open scoped ENNReal NNReal ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- The original scalar curvature as a smooth orbifold scalar. -/
def RiemannianMetric.smoothScalar : SmoothFunction A := ⟨g.scalar,fun p => by
  have h : g.scalar ∘ (A.chart p).project = metricScalarAt (g.lift p) := funext (g.scalar_project p)
  rw [h]
  exact metricScalar_smooth _⟩

theorem RiemannianMetric.smoothScalar_lift (p : X) : (g.smoothScalar.lift p) =
    (⟨metricScalarAt (g.lift p),metricScalar_smooth _⟩ : C^∞⟮model,(A.chart p).Domain; ℝ⟯) := by
  ext z
  exact g.scalar_project p z

/-- Twice the squared Ricci norm in a centered uniformizing chart. -/
def RiemannianMetric.ricciDissipation (x : X) : ℝ :=
  2 * normSq0S (g.lift x) (A.chart x).origin 2 (metricRicciAt (g.lift x) (A.chart x).origin)

variable {g} {f : SmoothFunction A}

theorem CylindricalModel.drift_scalar_eq_neg_ricciDissipation (H : CylindricalModel g f) (x : X) :
    driftedHeatOperator g f g.scalar x = -g.ricciDissipation x := by
  change driftedHeatOperator g f g.smoothScalar x = _
  rw [driftedHeatOperator_eq_weightedLift,g.smoothScalar_lift,
    gradientRicciSoliton_weightedLaplacian_scalar (H.steady x)]
  simp only [zero_mul,zero_sub,RiemannianMetric.ricciDissipation]

variable [MeasurableSpace X] [BorelSpace X] {G : MetricFlow.{v} (Iio (0 : ℝ))}
    {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Uniform reciprocal-time decay of the scalar mean, for all physical
terminal points including isolated singularities. -/
theorem CylindricalModel.integral_scalar_backward_le_two_div (S : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) :
    (∫ y, g.scalar y ∂(backwardProbabilityIn e t q s : Measure X)) ≤ 2 / ((t:ℝ)-s) := by
  let : ConnectedSpace X := S.connected
  let : CompleteSpace X := S.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric S.length
  obtain ⟨E,heq⟩ := constant_hamilton_energy S.steady
  have hR (x : X) : g.scalar x ≤ E := by
    rw [← heq x]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg (g.lift x) _ _)
  let a : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let τ := (t:ℝ)-s
  let k := τ⁻¹
  have hτ : 0 < τ := sub_pos.mpr s.property
  let V (r : ℝ) : SmoothFunction A := ⟨fun y => (1-k*(r-a))^2*g.scalar y + 2*k^2*(r-a),
    fun p => by
      change ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun z =>
        (1-k*(r-a))^2 * g.smoothScalar.lift p z + 2*k^2*(r-a))
      exact (contMDiff_const.mul (g.smoothScalar.lift p).contMDiff).add contMDiff_const⟩
  let dV := fun (r : ℝ) y => -2*k*(1-k*(r-a))*g.scalar y + 2*k^2
  apply le_trans (b := V t q)
  · apply integral_le_of_orbifold_compact_minorants (backwardProbabilityIn e t q s)
      g.smoothScalar S.scalar_nonneg hR
    intro φ hs hn hinit
    rw [integral_backwardProbabilityIn e t q s φ.continuous]
    apply S.kernelEvolution_le_supersolution he a t s.property (fun _ h => h.2.trans_lt t.property)
      V dV _ _ _ _ φ hs hn _ t ⟨s.property.le,le_rfl⟩ q
    · change ContinuousOn (fun z : ℝ × X => (1-k*(z.1-a))^2 * g.scalar z.2 +
          2*k^2*(z.1-a)) _
      have hc := g.continuous_scalar
      fun_prop
    · refine ⟨0,fun r hr x => add_nonneg (mul_nonneg (sq_nonneg _) (S.scalar_nonneg x))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hr.1))⟩
    · intro r _ x
      have h1 := ((hasDerivAt_id r).sub_const (a:ℝ)).const_mul k
      have h2 := (((h1.const_sub 1).pow 2).mul_const (g.scalar x)).add
        (((hasDerivAt_id r).sub_const (a:ℝ)).const_mul (2*k^2))
      change HasDerivWithinAt (fun z : ℝ => (1-k*(z-a))^2 * g.scalar x + 2*k^2*(z-a)) _ _ r
      convert h2.hasDerivWithinAt using 1 <;> first | rfl | dsimp only [dV,id_eq]; ring
    · intro r _ x
      let z := (A.chart x).origin
      let R := g.smoothScalar.lift x
      have hlift : (V r).lift x = (1-k*(r-a))^2 • R + ContMDiffMap.const (2*k^2*(r-a)) := by
        ext y
        rfl
      rw [driftedHeatOperator_eq_weightedLift,hlift,weightedLaplacian_add,
        weightedLaplacian_const_smul,weightedLaplacian_const,add_zero]
      have hs' := gradientRicciSoliton_weightedLaplacian_scalar (S.steady x) z
      have hR' : weightedLaplacian (g.lift x) (-(f.lift x)) R z ≤ -(g.scalar x)^2 / 2 := by
        dsimp only [R]
        rw [g.smoothScalar_lift,hs']
        have hh := BryantComparison.trace_sq_div_four_le_ricci_norm (g.lift x) z
        change (g.scalar x)^2 / 4 ≤ _ at hh
        linarith only [hh]
      change _ * weightedLaplacian (g.lift x) (-(f.lift x)) R z ≤ -2*k*(1-k*(r-a))*g.scalar x+2*k^2
      nlinarith only [mul_le_mul_of_nonneg_left hR' (sq_nonneg (1-k*(r-a))),
        sq_nonneg ((1-k*(r-a))*g.scalar x-2*k)]
    · intro x
      change φ x ≤ (1-k*((a:ℝ)-a))^2 * g.scalar x + 2*k^2*((a:ℝ)-a)
      simpa [RiemannianMetric.smoothScalar] using hinit x
  · change (1-τ⁻¹*τ)^2 * g.scalar q + 2*τ⁻¹^2*τ ≤ 2/τ
    rw [inv_mul_cancel₀ hτ.ne']
    field_simp
    ring_nf
    exact le_rfl

end BryantOrbifold
