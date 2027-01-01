import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceConclusion
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionReaction
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionHodge
import RicciFlow.VolumeDichotomy.SignedPrincipalFrame
import RicciFlow.VolumeDichotomy.SignedRadialDirection

/-! # The moving three-plane on the exterior scalar band in section four -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At every point of the exterior band one can choose a principal frame and smooth
horizontal representatives so that both estimates in (signed-projection) and the three
diagonal curvature evolution estimates hold with the same threshold and constant. -/
theorem original_moving_three_plane_estimates_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        |metricScalarAt g x / 2 - ∑ i, μ i| ≤ C*signedBandError (f x) ∧
        (∀ V : TangentSpace 𝓘(ℝ,E) x, g.inner x V V = 1 →
          |covDiv0SField g (signedPlaneTensor g G.normal) x ![V]| ≤ C*signedBandError (f x)) ∧
        ∀ t : Fin 3, let (i,j) := horizontalHodgePair t
          |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
            (signedDifferentiationFrame g hdim x)
            ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
            (2*(μ t^2 + μ i*μ j) - μ t)| ≤ C*signedBandError (f x) := by
  obtain ⟨Fe,Ce,he,hCe,hevo⟩ := original_projected_horizontal_evolution_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hPDE
  obtain ⟨Fd,Cd,hd,hCd,hdiv⟩ := original_signed_plane_divergence_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨Ft,Ct,ht,hCt,htrace⟩ := original_signed_projection_trace_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  let F := max (max Fe Fd) Ft
  let C := max (max Ce Cd) Ct
  have heF : Fe ≤ F := (le_max_left Fe Fd).trans (le_max_left _ _)
  have hdF : Fd ≤ F := (le_max_right Fe Fd).trans (le_max_left _ _)
  have heC : Ce ≤ C := (le_max_left Ce Cd).trans (le_max_left _ _)
  have hdC : Cd ≤ C := (le_max_right Ce Cd).trans (le_max_left _ _)
  refine ⟨F,C,he.trans heF,hCe.trans_le heC,?_⟩
  intro x hx hs
  have hxe := heF.trans hx
  have hxd := hdF.trans hx
  have hp : 0 < normGradSqFun g f x := by linarith [hn.2.2 x]
  obtain ⟨b,μ,hb,ho,hm⟩ := exists_horizontal_principal_four_basis g hdim x _
    (potentialUnitNormal_unit g f x hp)
  obtain ⟨G,hG⟩ := hevo x hxe hs b ho hb μ hm
  have hδ : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ht' := htrace x ((le_max_right _ _).trans hx) hs b ho hb
  rw [hm,Matrix.trace_diagonal] at ht'
  refine ⟨b,μ,G,hb,ho,hm,ht'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ),
    fun V hV => (hdiv x hxd hs G.normal G.normal_germ V hV).trans
      (mul_le_mul_of_nonneg_right hdC hδ),fun t => ?_⟩
  exact (hG t).trans (mul_le_mul_of_nonneg_right heC hδ)

end RicciFlow.VolumeDichotomy
