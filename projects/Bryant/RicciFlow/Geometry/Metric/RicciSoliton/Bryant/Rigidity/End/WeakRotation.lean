/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationForcing

/-! # Weak rotation control on the normal end

These statements run on the actual regular manifold. The drift constant may have
been obtained on a larger orbifold containing it. All calculations thereafter
take place in the single normal chart furnished by the spherical end.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {C : NormalEndChart g f} {A : Euc 4 →L[ℝ] Euc 4}

local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T3Space M] [SigmaCompactSpace M] in
theorem NormalEndChart.eventually_source (C : NormalEndChart g f) :
    ∀ᶠ x in L∞, x ∈ C.chart.source :=
  (tendsto_comap.eventually_gt_atTop C.start).mono (fun x hx => (C.source_iff x).mpr hx)

omit [SigmaCompactSpace M] in
theorem NormalEndChart.gram_coefficient (hg : C.WeakSphericalGeometry) : FluxCoefficient C.gram :=
  FluxCoefficient.of_jets (C.eventually_source.mono fun _ hx =>
    C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)) hg.gram_jets

omit [T3Space M] [SigmaCompactSpace M] in
theorem NormalEndChart.gram_orthogonal (C : NormalEndChart g f) :
    ∀ᶠ x in L∞, ∀ z, C.gram x (radialDirection x) z =
      C.gram x (radialDirection x) (radialDirection x) * inner ℝ (radialDirection x) z := by
  filter_upwards [C.eventually_source] with x hx
  have h := C.radial_inner hx (radialDirection x)
  change C.gram x (radialDirection x) (radialDirection x) =
    (1 - metricScalarAt g (C.chart x))⁻¹ * inner ℝ (radialDirection x) (radialDirection x) at h
  rw [real_inner_self_eq_norm_sq, norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx)),
    one_pow, mul_one] at h
  intro z
  rw [h]
  exact C.radial_inner hx z

namespace LawRotationData

variable (D : LawRotationData C A)

/-- Smoothness of the genuine corrected extension in Cartesian coordinates on the
end. No uniform derivative growth of this field is required. -/
theorem corrected_exterior_smooth : ExteriorSmooth (C.chartField D.corrected) :=
  C.eventually_source.mono fun _ hx => C.chartField_smoothAt D.corrected hx

/-- All signed components of the corrected Lie derivative are weighted errors,
including components in the variable tests used for mixed transport. -/
theorem weighted_strain (hg : C.WeakSphericalGeometry) (hs : PositiveSolitonChart g f)
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g))
    {u v : Euc 4 → Euc 4} (hu : FluxCoefficient u) (hv : FluxCoefficient v) :
    WeightedShell volume
      (fun x => cartesianStrain C.gram (C.chartField D.corrected) x (u x) (v x)) :=
  weightedShell_cartesianStrain hg D.corrected (correctedStrain g D.strain D.coefficient)
    (correctedStrain_realizes g f hs.soliton D.field D.coefficient D.strain D.realizes)
    (weightedShell_strainNorm hg _ D.weighted hneg) u v hu.size hv.size
    ((exteriorSmooth_cartesianStrain (C.gram_coefficient hg).smooth D.corrected_exterior_smooth
      hu.smooth hv.smooth).mono fun _ hx => hx.continuousAt)

/-- On the exterior, the radial action modulo the global drift constant is
dominated by the intrinsic corrected strain via its contracted trace. -/
theorem weighted_radial_action (hg : C.WeakSphericalGeometry) (hs : PositiveSolitonChart g f)
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g))
    (c : ℝ) (hconst : ∀ p, mvfderiv I₄ f p (D.corrected p) = c - divergenceG g D.corrected p) :
    WeightedShell volume (fun x => radialFieldAction (C.chartField D.corrected) x - c) := by
  let h := correctedStrain g D.strain D.coefficient
  have hh := correctedStrain_realizes g f hs.soliton D.field D.coefficient D.strain D.realizes
  have hI := weightedShell_strainNorm hg h D.weighted hneg
  have hq : ∀ᶠ x in L∞,
      ContinuousAt (fun y => radialFieldAction (C.chartField D.corrected) y - c) x :=
    (exteriorSmooth_radialAction D.corrected_exterior_smooth).mono fun _ hx =>
      hx.continuousAt.sub continuousAt_const
  apply hI.of_polynomial_bound hq zero_le_one 0
  filter_upwards [C.eventually_source] with x hx
  let p := C.chart x
  have htrace := divergence_sq_le_strain g D.corrected p (h p) (hh p)
  have hd : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  rw [hd] at htrace
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), one_mul] at htrace
  rw [C.radialAction_eq_potential_action D.corrected hx, hconst, sub_sub_cancel_left, abs_neg,
    pow_zero, one_mul, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact htrace

/-- The regular part of the corrected rotation argument, with every test in the
Euler equation constructed from the weak source data on the original metric. -/
theorem angular_distribution (hg : C.WeakSphericalGeometry) (hs : PositiveSolitonChart g f)
    (hneg : Integrable (fun p => Real.exp (-(f p / 2))) (riemannianVolumeMeasure I₄ M g))
    (hA : ∀ x, inner ℝ x (A x) = 0)
    (c : ℝ) (hconst : ∀ p, mvfderiv I₄ f p (D.corrected p) = c - divergenceG g D.corrected p)
    (e : Euc 4) :
    ShellDistributionDecay volume norm
      (angularErrorComponent (C.chartField D.corrected) A e) 1 := by
  obtain ⟨m, hm⟩ := hg.inverse_bound
  have hG := C.gram_coefficient hg
  apply angularErrorComponent_distribution A c hG D.corrected_exterior_smooth hm _
    C.gram_orthogonal (D.weighted_radial_action hg hs hneg c hconst) _
    (D.angularError_tendsto_of_chart hs hg hA) e
  · exact .of_forall (fun x v z => g.symm (C.chart x) _ _)
  · exact fun z => D.weighted_strain hg hs hneg FluxCoefficient.radial (hG.angularDual hm z)

end LawRotationData
end BryantBlueprint
