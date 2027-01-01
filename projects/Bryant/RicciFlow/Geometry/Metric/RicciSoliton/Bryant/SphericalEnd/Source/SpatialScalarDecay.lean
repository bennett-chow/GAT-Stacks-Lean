/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialEndCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.IntrinsicEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PotentialExhaustion

/-! # Vanishing of the physical scalar scale for a steady cylindrical limit

For the positive-potential convention, write `Q = ΔR/R² + 2|Ric|²/R²`. The
steady scalar equation gives `dR(∇f) = -R² Q`. At a physical center with
scalar `c > 0`, Cauchy–Schwarz in `G = c g` gives
`c Q² ≤ |∇f|²_g |dR_G|²_G`. The normalized cylinder has `Q = 2/3` and
constant scalar, so the physical scales vanish.
-/

noncomputable section
open Filter Set Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private def driftRatio (g : SmoothRiemannianMetric I₄ M) (p : M) :=
  ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ p / metricScalarAt g p ^ 2 +
    2 * (normSq0S g p 2 (metricRicciAt g p) / metricScalarAt g p ^ 2)

private theorem scalar_scale_le_gradient (hs : gradientRicciSoliton g (-f) 0)
    (p : M) (hc : 0 < metricScalarAt g p) :
    let c := metricScalarAt g p
    let G := scaleMetric c hc g
    c * (driftRatio g p)^2 ≤ normGradSqFun g f p *
      normSq0S G p 1 (iterCov G 0 (NormalEndChart.scalarCurvatureTensor G) 1 p) := by
  let c := metricScalarAt g p
  let G := scaleMetric c hc g
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let X := gradFun g f p
  have h := gradientRicciSoliton_weightedLaplacian_scalar hs p
  change weightedLaplacian g (-f) R p = _ at h
  rw [weightedLaplacian_apply, show gradFun g (⇑(-f)) p = -X from
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p), map_neg, neg_apply,
    sub_neg_eq_add, g.symm p X (gradFun g R p), inner_gradFun] at h
  have hd : mvfderiv I₄ (metricScalarAt G) p X = -c * driftRatio g p := by
    have hR : metricScalarAt G = fun y => c⁻¹ * metricScalarAt g y :=
      funext (metricScalarAt_scaleMetric c hc g)
    rw [hR,mvfderiv_const_mul_apply _ X ((metricScalar_smooth g).mdifferentiableAt (by simp))]
    simp only [zero_mul,zero_sub] at h
    change ΔG g R p + mvfderiv I₄ (metricScalarAt g) p X =
      -(2 * normSq0S g p 2 (metricRicciAt g p)) at h
    unfold driftRatio
    change c⁻¹ * _ = -c * (ΔG g R p / c^2 + 2 * (_ / c^2))
    field_simp [show c ≠ 0 from hc.ne']
    linarith only [h]
  let A := iterCov G 0 (NormalEndChart.scalarCurvatureTensor G) 1 p
  let N := normSq0S G p 1 A
  obtain ⟨b,hb⟩ := exists_orthonormal_basis G p
  have hcs := abs_apply_le_sqrt_normSq0S G p 1 b hb A (fun _ => X)
  have hv : A (fun _ => X) = -c * driftRatio g p :=
    (NormalEndChart.scalarCurvatureTensor_covStep_apply p X).trans hd
  rw [hv,Fin.prod_univ_one] at hcs
  have hn : 0 ≤ N := normSq0S_nonneg ..
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  change |-c * driftRatio g p| ^ 2 ≤ (√N * √(G.inner p X X)) ^ 2 at hsq
  simp only [sq_abs,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (metric_inner_self_nonneg G p X)] at hsq
  have hX : G.inner p X X = c * normGradSqFun g f p := scaleMetric_inner ..
  rw [hX] at hsq
  change c * (driftRatio g p)^2 ≤ normGradSqFun g f p * N
  apply (le_of_mul_le_mul_left _ hc)
  nlinarith only [hsq]

namespace PointedScalarCylinderCharts
variable {p : ℕ → M} (D : PointedScalarCylinderCharts g p)
include D

/-- The physical scale necessarily vanishes for a steady soliton with
bounded potential gradient along the centers. -/
theorem physical_scalar_limit (hs : gradientRicciSoliton g (-f) 0) {B : ℝ}
    (hB : ∀ᶠ i in atTop, normGradSqFun g f (p i) ≤ B) :
    Tendsto (fun i => metricScalarAt g (p i)) atTop (𝓝 0) := by
  have hQ := D.curvature_ratios.1.add ((tendsto_const_nhds (x := (2 : ℝ))).mul
    D.curvature_ratios.2)
  have hlow := hQ.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 0 + 2 * (1/3)))
  let N i := let G := scaleMetric (metricScalarAt g (p i)) (D.scalar_pos i) g
    normSq0S G (p i) 1 (iterCov G 0 (NormalEndChart.scalarCurvatureTensor G) 1 (p i))
  apply squeeze_zero' (.of_forall (fun i => (D.scalar_pos i).le)) (g := fun i => (4*B)*N i)
  · filter_upwards [hB,hlow] with i hi hq
    change 1/2 < driftRatio g (p i) at hq
    have h := scalar_scale_le_gradient hs (p i) (D.scalar_pos i)
    change metricScalarAt g (p i) * (driftRatio g (p i))^2 ≤ normGradSqFun g f (p i) * N i at h
    have hsquare : (1/2:ℝ)^2 ≤ (driftRatio g (p i))^2 :=
      pow_le_pow_left₀ (by norm_num) hq.le _
    have hh := mul_le_mul_of_nonneg_left hsquare (D.scalar_pos i).le
    have hn : 0 ≤ N i := normSq0S_nonneg ..
    nlinarith only [hh,h,mul_le_mul_of_nonneg_right hi hn]
  · simpa only [mul_zero] using tendsto_const_nhds (x := 4*B) |>.mul D.scalar_gradient_limit

end PointedScalarCylinderCharts

namespace HasSubsequentialScalarCylinderCharts
variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {z : ι → M}
  (D : HasSubsequentialScalarCylinderCharts g L z)
include D

theorem scalar_tendsto_zero (hs : gradientRicciSoliton g (-f) 0) {B : ℝ}
    (hB : ∀ᶠ i in L, normGradSqFun g f (z i) ≤ B) :
    Tendsto (fun i => metricScalarAt g (z i)) L (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro y hy
  obtain ⟨σ,hσ,⟨C⟩⟩ := D y hy
  exact ⟨σ,C.physical_scalar_limit hs (hσ.tendsto_atTop.eventually (hy.eventually hB))⟩

end HasSubsequentialScalarCylinderCharts

namespace SmoothCylindricalModel

omit [IsManifold I₄ ∞ M] [T3Space M] in
private theorem countablyGenerated_cocompact [SigmaCompactSpace M] :
    (cocompact M).IsCountablyGenerated := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Cart M
  let K := CompactExhaustion.choice M
  have hbasis : (cocompact M).HasBasis (fun _ : ℕ => True) (fun n => (K n)ᶜ) := by
    constructor
    intro s
    rw [mem_cocompact]
    constructor
    · rintro ⟨T,hT,hTs⟩
      obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hT
      exact ⟨n,trivial,(compl_subset_compl.mpr hn).trans hTs⟩
    · rintro ⟨n,_,hn⟩
      exact ⟨K n,K.isCompact n,hn⟩
  exact hbasis.isCountablyGenerated

/-- The physical scalar decays on the whole end of the unnormalized soliton. -/
theorem scalar_tendsto_zero_of_scalar_cylinder_charts [SigmaCompactSpace M]
    (H : SmoothCylindricalModel g f) (h : HasSubsequentialScalarCylinderCharts g (cocompact M) id) :
    Tendsto (metricScalarAt g) (cocompact M) (𝓝 0) := by
  let := countablyGenerated_cocompact (M := M)
  obtain ⟨B,_,_,hb⟩ := H.exists_energy_and_gradient_bound
  exact h.scalar_tendsto_zero H.steady (.of_forall hb)

/-- On the raw complete smooth soliton the same spatial compactness gives
both eventual positivity and exhaustion of the unnormalized potential. -/
theorem raw_of_scalar_cylinder_charts [SigmaCompactSpace M] (H : SmoothCylindricalModel g f)
    (h : HasSubsequentialScalarCylinderCharts g (cocompact M) id) :
    (∀ᶠ x in cocompact M, 0 < metricScalarAt g x) ∧ Tendsto (f : M → ℝ) (cocompact M) atTop := by
  let := countablyGenerated_cocompact (M := M)
  exact H.raw_of_cylindrical_curvature (H.scalar_tendsto_zero_of_scalar_cylinder_charts h)
    h.curvature_ratios.1 h.curvature_ratios.2

end SmoothCylindricalModel

namespace NormalEndChart
variable (C : NormalEndChart g f)

/-- Spatial subsequential chart convergence implies the potential-weighted
curvature estimates and both physical cylinder ratios on the full normal chart. -/
theorem ambient_estimates_of_scalar_cylinder_charts (hs : PositiveSolitonChart g f)
    (h : HasSubsequentialScalarCylinderCharts g L∞ C.chart) :
    C.ScaledCurvatureEstimates ∧
    Tendsto (fun x => ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x)^2) L∞ (𝓝 0) ∧
    Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x)^2) L∞ (𝓝 (1/3 : ℝ)) := by
  have hB : ∀ᶠ x in L∞, normGradSqFun g f (C.chart x) ≤ 1 := by
    apply Eventually.of_forall
    intro x
    change g.inner _ (gradFun g f _) (gradFun g f _) ≤ 1
    linarith only [hs.hamilton (C.chart x),hs.scalar_pos (C.chart x)]
  have hR := h.scalar_tendsto_zero hs.soliton hB
  obtain ⟨hlap,hric⟩ := h.curvature_ratios
  have hlead := C.scalar_leading_of_cylindrical_curvature hs.soliton hR h.eventually_scalar_pos
    hlap hric
  exact ⟨C.scaledCurvatureEstimates_of_scalar_rescalings h.eventually_scalar_pos hlead
    h.curvature_jet_uniform,hlap,hric⟩

/-- The complete smooth normalized end contract from subsequential local cylinder
charts, a whole normal end chart and potential exhaustion. -/
def sphericalEndOfScalarCylinderCharts [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (hf : Tendsto (f : M → ℝ) (cocompact M) atTop)
    (h : HasSubsequentialScalarCylinderCharts g L∞ C.chart) :
    {D : NormalEndChart g f // IntrinsicSphericalEndEstimates D} := by
  obtain ⟨hc,hlap,hric⟩ := C.ambient_estimates_of_scalar_cylinder_charts hs h
  exact C.sphericalEndOfCylindricalCurvature hs hf hc hlap hric

end NormalEndChart
end BryantBlueprint

namespace BryantOrbifold.SmoothExterior
open BryantBlueprint
universe u
variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type u} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N]

/-- The complete normalized orbifold end contract, assuming local cylindrical
compactness on the designated exterior and exhaustion on the underlying orbifold. -/
def sphericalEndOfScalarCylinderCharts (E : SmoothExterior g f N)
    (C : NormalEndChart E.metric E.potential) (hs : SolitonEquations g f)
    (hf : Tendsto f (cocompact X) atTop)
    (h : HasSubsequentialScalarCylinderCharts E.metric (comap (norm : V → ℝ) atTop) C.chart) :
    SphericalExterior g f := by
  obtain ⟨hc,hlap,hric⟩ := C.ambient_estimates_of_scalar_cylinder_charts (E.soliton hs) h
  exact E.sphericalEndOfCylindricalCurvature C hs hf hc hlap hric

end BryantOrbifold.SmoothExterior
