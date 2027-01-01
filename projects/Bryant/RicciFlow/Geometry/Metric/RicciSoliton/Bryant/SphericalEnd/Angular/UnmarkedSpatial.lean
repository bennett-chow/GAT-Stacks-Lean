/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedLevels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedMovingForms

/-! # Intrinsic variation bounds from ordinary smooth cylindrical patches

No fixed-angular jet bounds occur in the spatial input. Hessian and
gradient identities of the soliton identify the true pointed level sets
inside the spatial charts used to read those jets.
-/

open Set Filter Manifold Metric Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart
local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (C : NormalEndChart g f)

/-- An unmarked spatially cylindrical patch about a sequence of physical level points.

The compact convex subpatch is required to contain a neighborhood of its origin.
The only jets in this data are Gram entries of the ambient rescaled metrics. -/
structure CenteredSpatialRoundCharts (s : ℕ → Ioi C.start) (q : ℕ → S) where
  window : Set V
  open_window : IsOpen window
  subpatch : Set V
  compact_subpatch : IsCompact subpatch
  convex_subpatch : Convex ℝ subpatch
  subpatch_inside : subpatch ⊆ window
  origin : (0 : V) ∈ interior subpatch
  scale : ℕ → ℝ
  positive_scale : ∀ n, 0 < scale n
  scale_limit : Tendsto scale atTop (𝓝 0)
  chart : ℕ → V → M
  local_chart : ∀ n, IsLocalDiffeomorph J I₄ ∞ (chart n)
  injective_chart : ∀ n, InjOn (chart n) (interior subpatch)
  chart_origin : ∀ n, chart n 0 = C.levelSphereMap (s n) (q n)
  sphere_scale : ℝ
  sphere_scale_pos : 0 < sphere_scale
  angular : E₃ → S
  angular_local : IsLocalDiffeomorph I₃ I₃ ∞ angular
  gram : ∀ i j, MapCInfConvergenceOnCompacts window
    (fun n => chartGramOnE (spatialChartMetric g (scale n) (positive_scale n)
      (chart n) (local_chart n)) 0 i j)
    (chartGramOnE (roundPatchMetric sphere_scale sphere_scale_pos angular angular_local) 0 i j)

private theorem immersion_plane {b : E₃ → E₃} (hb : ContDiff ℝ ∞ b)
    (hd : ∀ x, Injective (mfderiv I₃ I₃ b x)) (x : E₃) :
    Injective (mfderiv I₃ J (fun y => (b y, (0 : ℝ))) x) := by
  let l := fun y => (b y, (0 : ℝ))
  have hl : ContDiff ℝ ∞ l := hb.prodMk contDiff_const
  have h : (mfderiv J I₃ Prod.fst (l x)).comp (mfderiv I₃ J l x) = mfderiv I₃ I₃ b x := by
    rw [← mfderiv_comp x differentiableAt_fst.mdifferentiableAt
      (hl.contMDiff.mdifferentiableAt (by simp))]
    rfl
  intro v w hvw
  apply hd x
  calc
    mfderiv I₃ I₃ b x v = ((mfderiv J I₃ Prod.fst (l x)).comp (mfderiv I₃ J l x)) v :=
      congrArg (fun A : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ (b x) => A v) h.symm
    _ = mfderiv J I₃ Prod.fst (l x) (mfderiv I₃ J l x w) :=
      congrArg (mfderiv J I₃ Prod.fst (l x)) hvw
    _ = mfderiv I₃ I₃ b x w :=
      congrArg (fun A : TangentSpace I₃ x →L[ℝ] TangentSpace I₃ (b x) => A w) h

/-- Recentered intrinsic Ricci, metric and scalar convergence for the marked
levels follows from ordinary spatial round convergence and the relative
normalization of the spatial and level metrics. -/
theorem moving_ricci_of_spatial_round_charts
    (hs : PositiveSolitonChart g f) {s : ℕ → Ioi C.start} {q : ℕ → S}
    (D : CenteredSpatialRoundCharts C s q) {p : ℝ} (hp : 0 < p)
    (hpc : Tendsto (fun n => (4 * (s n : ℝ) * D.scale n ^ 2)⁻¹) atTop (𝓝 p)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ H : MovingLevelConvergence
      (fun n => C.normalizedLevelMetric (s (σ n))) (fun n => C.tangentialRicci (s (σ n))) (q ∘ σ),
      MapCInfConvergenceOnCompacts H.window
        (fun n => C.centeredLevelScalar (H.charts n) (s (σ n))) (fun _ => 0) := by
  obtain ⟨σ, hσ, G, b, hb, _, him, hd, hcharts⟩ :=
    C.exists_marked_level_graphs_of_spatial_round_limit hs D.open_window D.compact_subpatch
      D.subpatch_inside D.convex_subpatch D.origin D.scale D.positive_scale D.scale_limit
      D.chart D.local_chart D.injective_chart D.sphere_scale D.sphere_scale_pos D.angular
      D.angular_local D.gram s q D.chart_origin
  choose d hf using hcharts
  let τ := fun n => σ (n + G.start)
  have hτ : StrictMono τ := hσ.comp (fun _ _ h => Nat.add_lt_add_right h G.start)
  refine ⟨τ, hτ, ?_⟩
  exact C.moving_level_ricci_of_spatial_graphs D.open_window (D.scale ∘ τ)
    (fun n => D.positive_scale (τ n))
    (D.scale_limit.comp hτ.tendsto_atTop) (D.chart ∘ τ) (fun n => D.local_chart (τ n))
    (roundPatchMetric D.sphere_scale D.sphere_scale_pos D.angular D.angular_local)
    (fun i j => (D.gram i j).comp_tendsto_atTop hτ.tendsto_atTop) (s ∘ τ) (q ∘ τ) d
    p hp (hpc.comp hτ.tendsto_atTop) (fun n x => G.graph n (b x)) (fun x => (b x, (0 : ℝ)))
    (G.compressed_graph_convergence b hb him) (G.compressed_graph_smooth b hb him)
    (hb.prodMk contDiff_const)
    (fun n x => D.subpatch_inside (interior_subset (G.graph_in_chart n (him x))))
    (fun x => D.subpatch_inside (interior_subset (G.limit_in_chart (him x))))
    (immersion_plane hb hd) hf

/-- Every intrinsic spatial derivative of the logarithmic metric velocity is
uniformly bounded along the end when each escaping sequence admits ordinary
smoothly cylindrical spatial patches at comparable level scale. -/
theorem velocity_jets_bounded_of_spatial_round_charts
    (hs : PositiveSolitonChart g f)
    (hR : ∀ᶠ s : ℝ in atTop, ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1 / 2)
    (hsp : ∀ (s : ℕ → Ioi C.start), Tendsto (fun n => (s n : ℝ)) atTop atTop →
      ∀ q : ℕ → S, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ D : CenteredSpatialRoundCharts C (s ∘ σ) (q ∘ σ), ∃ p > 0,
        Tendsto (fun n => (4 * (s (σ n) : ℝ) * D.scale n ^ 2)⁻¹) atTop (𝓝 p))
    (j : ℕ) : ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ q, s * tensor02CovDerivNormWith j
      (C.levelMetricVelocity s) (C.normalizedLevelMetric s) (C.normalizedLevelMetric s) q ≤ B := by
  apply C.velocity_jets_bounded_of_unmarked_ricci_charts _ j
  intro s hst q
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hst.eventually hR)
  let off := fun n : ℕ => n + N
  have hoff : StrictMono off := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨σ, hσ, D, p, hp, hpc⟩ := hsp (s ∘ off) (hst.comp hoff.tendsto_atTop) (q ∘ off)
  obtain ⟨τ, hτ, H, hv⟩ := C.moving_ricci_of_spatial_round_charts hs D hp hpc
  exact ⟨off ∘ σ ∘ τ, hoff.comp (hσ.comp hτ), H, fun n => hN _ (Nat.le_add_left _ _), hv⟩

/-- For scalar-normalized charts, the already known limit `s R → 3/2`
gives the relative normalization `(4s c²)⁻¹ → 1/6` on every chosen
subsequence, independently of the angular centers. -/
theorem velocity_jets_bounded_of_scalar_spatial_round_charts
    (hs : PositiveSolitonChart g f)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x))
      (comap (norm : V₄ → ℝ) atTop) (𝓝 0))
    (hlead : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : V₄ → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (hsp : ∀ (s : ℕ → Ioi C.start), Tendsto (fun n => (s n : ℝ)) atTop atTop →
      ∀ q : ℕ → S, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ D : CenteredSpatialRoundCharts C (s ∘ σ) (q ∘ σ), ∀ n,
        D.scale n ^ 2 = metricScalarAt g (C.levelSphereMap (s (σ n)) (q (σ n))))
    (j : ℕ) : ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ q, s * tensor02CovDerivNormWith j
      (C.levelMetricVelocity s) (C.normalizedLevelMetric s) (C.normalizedLevelMetric s) q ≤ B := by
  apply C.velocity_jets_bounded_of_spatial_round_charts hs _ _ j
  · filter_upwards [eventually_gt_atTop C.start,
      eventually_comap.mp (hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))]
      with s hst hbound q
    exact hbound _ (by
      simp [norm_smul, norm_eq_of_mem_sphere q, abs_of_pos (C.start_pos.trans hst)])
  · intro s hst q
    obtain ⟨σ, hσ, D, hD⟩ := hsp s hst q
    let y := fun n => (s (σ n) : ℝ) • (q (σ n) : V₄)
    have hy (n : ℕ) : ‖y n‖ = (s (σ n) : ℝ) := by
      simp [y, norm_smul, norm_eq_of_mem_sphere, abs_of_pos (C.start_pos.trans (s _).prop)]
    have hEscape : Tendsto y atTop (comap (norm : V₄ → ℝ) atTop) :=
      tendsto_comap_iff.mpr ((hst.comp hσ.tendsto_atTop).congr fun n => (hy n).symm)
    have hscale : Tendsto (fun n => (s (σ n) : ℝ) * D.scale n ^ 2) atTop (𝓝 (3/2 : ℝ)) := by
      apply (hlead.comp hEscape).congr
      intro n
      change ‖y n‖ * _ = _
      rw [hy, hD]
      rfl
    have hlim := ((tendsto_const_nhds (x := (4 : ℝ))).mul hscale).inv₀ (by norm_num)
    refine ⟨σ, hσ, D, 1/6, by norm_num, ?_⟩
    convert hlim using 1
    · funext n
      rw [mul_assoc]
    · norm_num

end BryantBlueprint.NormalEndChart
