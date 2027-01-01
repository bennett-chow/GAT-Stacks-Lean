/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CovectorDerivative

/-! The reversed physical vector mass, differentiated through the original volume. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless]
private local instance modelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The forward physical vector integral has both negative Ricci and negative volume terms. -/
theorem vector_mass_forward_derivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (v w : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hv : HasCompactSupport (v : VectorField I M)) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun r => ∫ x, (S.base.metric r).inner x (v x) (w x) ∂μ S r)
      (∫ x, -2 * ricciTensor (S.base.metric t) x (v x) (w x) -
        S.scalar t x * (S.base.metric t).inner x (v x) (w x) ∂μ S t) t := by
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => (S.base.metric p.1).inner p.2 (v p.2) (w p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact ((hS.smoothMetric.pairSmoothAt (D.regular_isOpen.mem_nhds hp.1)
      ![v, w]).of_le (by simp)).contMDiffWithinAt
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    S.base.metric D.regular_isOpen
    (MetricFamilySmoothOn.chartGramMatrix_contDiffOn hS.smoothMetric (Subset.rfl))
    (fun r x => (S.base.metric r).inner x (v x) (w x)) hs hv
    (fun r _ x hx => by
      have hz : v x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, map_zero, zero_apply]) ht
  simp only [riemannianMeasureFamily_def] at hd
  convert hd using 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [(metric_pair_derivative_source S hS ht x (v x) (w x)).deriv,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.base.metric
      (fun y a b => metric_pair_derivative_source S hS ht y a b) x]
  dsimp [SolutionOn.scalar, SolutionFamily.scalar]
  ring

/-- Reversing the clock reverses both mass variations, on the original supported domain. -/
theorem vectorMassContract {D : RealTimeInterval} :
    VectorMassContract (I := I) (M := M) (D := D) := by
  intro S hS Ω _ _ v w hv _ hsv _ c τ ht
  have hzero (x : M) (hx : x ∉ Ω) : v x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hvx => hx (hsv hvx))
  have hd := (vector_mass_forward_derivative S hS v w hv ht).comp τ
    ((hasDerivAt_const τ c).sub (hasDerivAt_id τ))
  have he (q : ℝ) : reversedVectorMass S Ω c q v w =
      ∫ x, (S.base.metric (c - q)).inner x (v x) (w x) ∂μ S (c - q) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x hx]
    simp
  have hdot : (∫ x, -2 * ricciTensor (S.base.metric (c - τ)) x (v x) (w x) -
      S.scalar (c - τ) x * (S.base.metric (c - τ)).inner x (v x) (w x)
      ∂μ S (c - τ)) * (0 - 1) = reversedVectorMassDot S Ω c τ v w := by
    rw [zero_sub, mul_neg_one, ← integral_neg, reversedVectorMassDot,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · apply integral_congr_ae
      filter_upwards [] with x
      ring
    · rw [hzero x hx]
      simp
  change HasDerivAt
    (fun q => ∫ x, (S.base.metric (c - q)).inner x (v x) (w x) ∂μ S (c - q)) _ τ at hd
  rw [hdot] at hd
  simpa only [he] using hd

/-- All reverse pointwise and integrated clauses use the same actual clock and measure. -/
theorem reversedDerivativeFamily {D : RealTimeInterval} :
    ReversedDerivativeFamily (I := I) (M := M) (D := D) := by
  refine ⟨?_, vectorMassContract⟩
  intro S hS h c τ ht x
  exact ⟨fun v w => reversed_metric_pair_derivative_source S hS c τ ht x v w,
    reversed_density_derivative_source S hS h c τ ht x⟩
end Pro.MovingMass
