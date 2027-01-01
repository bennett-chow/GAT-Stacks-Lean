/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateCanonical
import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem

/-! # Closed-flow regularity for one compactly approximable test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open RicciFlow.Bamler.Entropy
open ProbabilityTheory
open scoped ENNReal

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- Compact approximation is needed only for the coordinate and pole being tested. -/
def SingleHeatCoordinateTest.HasInteriorCompactApproximation
    {hn : normalizedGradientRicciSoliton g f}
    {μ : ℝ → Measure M} {ε r : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn μ ε r Y) : Prop :=
  ∀ (a b : ℝ), a < b → Icc a b ⊆ Ioo (-ε⁻¹) (-ε) →
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    ∃ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M), IsOpen U ∧ Icc a b ⊆ U ∧ IsCompact C ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) ∧
      (∀ t ∈ U, ∀ x ∉ C, w t x = 0) ∧
      (∫⁻ t in Icc a b, ENNReal.ofReal
        (∫ x, unitCoordinateError G (Icc a b) w t x ∂μ (t/q))) ≤ ENNReal.ofReal (2*ε)

/-- One tolerance serves all centers, radii, and individually approximable coordinates.
The closed-flow regularity theorem is applied after choosing the coordinate. -/
theorem CandidateCanonicalLimitWitness.exists_regularity_of_interior_compact_test
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (h17 : BamlerUnitSplitStaticStatement E N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ (p : M) (r : ℝ) (Y : ℝ → M → ℝ) (hY : SingleHeatCoordinateTest hn (μ p) ε r Y),
      hY.HasInteriorCompactApproximation →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε*r → AdmissibleCurvatureCylinder hn p ρ := by
  obtain ⟨η₀,h₀,hreg⟩ := W.admissibleCylinder_of_compact_model_tests h17
    (pengLu_conjugate_kernel_compactness E M N) μ hprob hmin
  obtain ⟨η,δ,ε,l,u,v,hη,hη₁,hδ,hsmall,hε,hεδ,hεη,hH,hwin,hu,huv,hv,hl,hpast,hdepth⟩ :=
    exists_regularity_parameters h₀
  refine ⟨ε,hε.1,hε.2,?_⟩
  intro p r Y hY hcut ρ hρ hρr
  let q := (r^2)⁻¹
  have hr := sq_pos_of_pos hY.radius_pos
  have hq : 0 < q := inv_pos.mpr hr
  let G := localSignScaledMetric hn q hq
  let a := splittingStart 0 δ 1
  let b := splittingEnd 0 δ 1
  have hab : a < b := (splitting_time_order (T := (0:ℝ)) hδ.1 hδ.2 zero_lt_one).1
  obtain ⟨w,U,C,hU,hJU,hC,hw,hz,hbudget⟩ := hcut a b hab hH
  obtain ⟨hunit,_⟩ := hY.unit_tests
  have hi (t : ℝ) (ht : t ∈ Icc u v) : Integrable (metricScalarAt (G t)) (μ p (t/q)) := by
    have hh := Ioo_subset_Icc_self (hwin ht)
    have he : t/q = t*r^2 := by dsimp only [q]; rw [div_inv_eq_mul]
    have hh' : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := he ▸
      ⟨mul_le_mul_of_nonneg_right hh.1 hr.le,mul_le_mul_of_nonneg_right hh.2 hr.le⟩
    have hR := (hY.scalar_integrable _ hh').const_mul q⁻¹
    have heq : metricScalarAt (G t) = fun x => q⁻¹ * scalarCanonicalScalar hn (t/q) x :=
      funext fun x => DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric q hq _ x
    rw [heq]
    exact hR
  let τ := ε/(1+(b-a))
  have hd : 0 < 1+(b-a) := by linarith only [hab]
  have hτ : 0 < τ := div_pos hε.1 hd
  have herr : τ * (b-a) ≤ ε := by
    have he : τ * (1+(b-a)) = ε := by dsimp [τ]; field_simp
    linarith only [he,hτ]
  apply hreg η hη hη₁ δ hδ hsmall q hq l u v p hl hpast hdepth hu huv hv hi
    (fun t ht => ((hunit t (Ioo_subset_Icc_self (hwin ht))).1).trans (by linarith only [hεη,hε.1]))
    w U C hU hJU hC hw hz τ hτ _ ρ hρ
    (regularity_rescaled_radius_lt hY.radius_pos hρr (by linarith only [hεη,hε.1]))
  change (∫⁻ t in Icc a b, ENNReal.ofReal (∫ x, unitCoordinateError G (Icc a b) w t x
    ∂μ p (t/q))) + ENNReal.ofReal τ * volume (Icc a b) ≤ ENNReal.ofReal δ
  rw [Real.volume_Icc,← ENNReal.ofReal_mul hτ.le]
  apply (add_le_add hbudget (ENNReal.ofReal_le_ofReal herr)).trans
  rw [← ENNReal.ofReal_add (by linarith only [hε.1]) hε.1.le]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hεδ,hε.1])

/-- For the coordinate used in the manuscript the compact approximants have been
constructed. Its cylinder follows on the whole two-sided time interval. -/
theorem CandidateCanonicalLimitWitness.exists_canonical_coordinate_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) (h17 : BamlerUnitSplitStaticStatement E N)
    (κ : M → Kernel ℝ M) [∀ p, IsMarkovKernel (κ p)]
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (p : M) (r : ℝ),
      SingleHeatCoordinateTest hn (fun t => κ p t) ε r (scalarCanonicalCoordinate hn p) →
      ∀ ρ : ℝ, 0 < ρ → ρ < ε*r → AdmissibleCurvatureCylinder hn p ρ := by
  obtain ⟨ε, hε, hsmall, hreg⟩ := W.exists_regularity_of_interior_compact_test h17
    (fun p t => κ p t) (fun _ _ => inferInstance) hmin
  refine ⟨ε, hε, hsmall, ?_⟩
  intro p r hY
  apply hreg p r (scalarCanonicalCoordinate hn p) hY
  intro a b hab hband
  exact hY.exists_compact_scalarCanonicalCoordinate_approximation hdim (κ p) p hab hband

end RicciFlow.VolumeDichotomy
