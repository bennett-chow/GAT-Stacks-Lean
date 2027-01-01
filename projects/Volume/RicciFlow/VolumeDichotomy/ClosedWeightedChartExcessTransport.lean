/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedTestIntegral
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Topology.LocallyUniformConvergence

/-! # Weighted gradient excess of an assembled test on one chart -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- Integrate a moving observation using a single compact weight extended by zero on
the physical rows. The observation need only converge on the comparison chart. -/
theorem closedChart_weighted_integral_tendsto
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (w : M → ℝ) (cw : Continuous w) (compact : HasCompactSupport w)
    (u : ℕ → N → ℝ) (v : M → ℝ) (cu : ∀ i, Continuous (u i))
    (lim : TendstoLocallyUniformly (fun i => u i ∘ e i) v atTop) :
    Tendsto (fun i => ∫ x, (e i).extend w 0 x * u i x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)) atTop
      (𝓝 (∫ x, w x * v x ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  classical
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  let C := tsupport w
  let m i := localPullMetric (G i) (e i) (he i)
  have constant : TendstoUniformly (fun _ : ℕ => w) w atTop :=
    fun _ hu => .of_forall fun _ _ => refl_mem_uniformity hu
  have uc (i : ℕ) := (cu i).comp (he i).contMDiff.continuous
  have cont : ∀ᶠ i in atTop, Continuous (u i ∘ e i) := .of_forall uc
  have data := constant.tendstoLocallyUniformly.mul₀ lim cw (lim.continuous cont.frequently)
  have mass := closedLine_signed_chart_integral_tendsto m g (fun K hK => hg K hK 0)
    (fun i x => w x * u i (e i x)) (fun x => w x * v x)
    (.of_forall fun i => cw.mul (uc i)) data (C := C) compact
  have zero (x : M) (hx : x ∉ C) : w x = 0 :=
    not_not.mp fun nz => hx (subset_tsupport w nz)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := C) (fun x hx => by rw [zero x hx,zero_mul])]
  apply mass.congr'
  refine .of_forall fun i => ?_
  let W x := (e i).extend w 0 x * u i x
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)
  have van (x : N) (hx : x ∉ e i '' C) : W x = 0 := by
    by_cases hit : x ∈ range (e i)
    · obtain ⟨y,rfl⟩ := hit
      change (e i).extend w 0 (e i y) * u i (e i y) = 0
      rw [(hi i).extend_apply,zero y (fun hy => hx ⟨y,hy,rfl⟩),zero_mul]
    · change (e i).extend w 0 x * u i x = 0
      rw [extend_apply' _ (0 : N → ℝ) _ hit,Pi.zero_apply,zero_mul]
  have emb := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (he i).contMDiff.continuous (hi i) (he i).isOpenMap).measurableEmbedding
  have push := riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    (m i) (G i) (e i) (he i) (hi i) (fun _ _ _ => localPullMetric_inner _ _ _ _ _ _) C
  change _ = ∫ x, W x ∂ν
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero van,← push,emb.integral_map]
  exact integral_congr_ae (.of_forall fun x => by simp only [W,(hi i).extend_apply])

/-- When the pulled-back scalar jets converge, the physical excess above any fixed
slope has the same limit against every compact weight on that chart. -/
theorem closedChart_weighted_gradient_excess_tendsto
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (w : M → ℝ) (cw : Continuous w) (compact : HasCompactSupport w)
    (φ : ℕ → N → ℝ) (f : M → ℝ) (sφ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i))
    (sf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f)
    (jet : ∀ x, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (φ i ∘ e i)) (scalarOnE (I := 𝓡 d) x f)) (L : ℝ) :
    let excess q := max (Real.sqrt q - L) 0
    Tendsto (fun i => ∫ x, (e i).extend w 0 x * excess (normGradSqFun (G i) (φ i) x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)) atTop
      (𝓝 (∫ x, w x * excess (normGradSqFun g f x) ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  intro excess
  have smooth := closedLine_actual_later_gradient_pairing G g e he hg (fun _ => φ) (fun _ => f)
    (.of_forall fun i _ => sφ i) (fun _ => sf) (fun _ => jet)
  have lim : TendstoLocallyUniformly (fun i => normGradSqFun (G i) (φ i) ∘ e i)
      (normGradSqFun g f) atTop := smooth
  have ce : Continuous excess := (Real.continuous_sqrt.sub continuous_const).max continuous_const
  exact closedChart_weighted_integral_tendsto G g e he hi hg w cw compact _ _
    (fun i => ce.comp (normGradSqFun_contMDiff (G i) (sφ i)).continuous)
    (tendstoLocallyUniformlyOn_univ.mp (lim.tendstoLocallyUniformlyOn.comp_of_continuousAt
      (normGradSqFun_contMDiff g sf).continuous.continuousOn (fun _ _ => ce.continuousAt)))

end RicciFlow.VolumeDichotomy
