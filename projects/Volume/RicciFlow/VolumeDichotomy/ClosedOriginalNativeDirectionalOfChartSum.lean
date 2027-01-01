/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWholeAtlasIsometry
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat
import RicciFlow.VolumeDichotomy.ClosedFiniteChartDirectionalSupport
import RicciFlow.VolumeDichotomy.ClosedLimitChartExcessIntegral
import RicciFlow.VolumeDichotomy.ClosedExcessSupportPartition

/-! # The limiting absolute derivative is the true whole-atlas observable -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Manifold DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 650000 in
-- Two native scalar gradients are compared through the same whole-chart isometries.
/-- The partition sum of absolute full-seed derivatives is exactly the native
whole-atlas absolute derivative, pointwise after zero extension and integrated
against every finite ambient measure, including each actual transition kernel. -/
theorem original_partition_sum_eq_native_absolute_directional (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ι) (b : B → ι) (ha : ∀ j, t.val ∈ interior (K (a j)).lim.times)
    (hb : ∀ k, t.val ∈ interior (K (b k)).lim.times) (pa : ∀ j, (K (a j)).lim.Carrier)
    (pb : ∀ k, (K (b k)).lim.Carrier)
    (w : ∀ j, (K (a j)).lim.Carrier → ℝ) (sw : ∀ j, ContMDiff (𝓡 (K (a j)).lim.dim) 𝓘(ℝ) ∞ (w j))
    (cw : ∀ j, HasCompactSupport (w j)) (f : ∀ k, (K (b k)).lim.Carrier → ℝ)
    (cf : ∀ k, HasCompactSupport (f k))
    (u : ∀ j, (K (a j)).lim.Carrier → ℝ) :
    let n := Module.finrank ℝ E
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    let G := (SliceManifold.metric F t n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    let A₀ j := (K (a j)).lim.slice ⟨t, interior_subset (ha j)⟩
    let B₀ k := (K (b k)).lim.slice ⟨t, interior_subset (hb k)⟩
    let v j (y : (K (a j)).lim.Carrier) := ∑ k, (B₀ k).extend (f k) 0 (A₀ j y)
    let d j y := ((K (a j)).lim.metric t).inner y
      (gradientFun ((K (a j)).lim.metric t) (u j) y)
      (gradientFun ((K (a j)).lim.metric t) (v j) y)
    ∀ (b₀ f₀ : V → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ b₀ → ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f₀ →
      (∀ z, (∑ k, (B₀ k).extend (f k) 0 z) = e.extend f₀ 0 z) →
      (∀ j x, e.extend b₀ 0 (A₀ j x) = u j x) →
      (∀ k x, x ∈ tsupport (f k) → ∑ j, (A₀ j).extend (w j) 0 (B₀ k x) = 1) →
      let U y := |G.inner y (gradientFun G b₀ y) (gradientFun G f₀ y)|
      (∀ z, (∑ j, (A₀ j).extend (fun y => w j y * |d j y|) 0 z) = e.extend U 0 z) ∧
      ∀ (μ : Measure (F.Slice t)) [IsFiniteMeasure μ],
        (∑ j, ∫ z, (A₀ j).extend (fun y => w j y * |d j y|) 0 z ∂μ) =
          ∫ z, e.extend U 0 z ∂μ := by
  classical
  intro n F V G e A₀ B₀ v d b₀ f₀ sb sf recover coordinate partition U
  have ie : Injective e := (SliceManifold.injective_toSlice t.2).comp Subtype.val_injective
  choose aV da ia ga ea using fun j =>
    P.original_whole_chart_in_native_slice σ K t (a j) (ha j) (pa j)
  choose bV db ib _ eb using fun k =>
    P.original_whole_chart_in_native_slice σ K t (b k) (hb k) (pb k)
  have ae j z : e (aV j z) = A₀ j z := ea j z
  have be k z : e (bV k z) = B₀ k z := eb k z
  have av (j : A) : v j = f₀ ∘ aV j := by
    funext z
    have cv := recover (A₀ j z)
    exact cv.trans ((congrArg (e.extend f₀ 0) (ae j z).symm).trans (ie.extend_apply f₀ 0 _))
  have uv (j : A) : u j = b₀ ∘ aV j := by
    funext z
    exact (coordinate j z).symm.trans
      ((congrArg (e.extend b₀ 0) (ae j z).symm).trans (ie.extend_apply b₀ 0 _))
  let D y := G.inner y (gradientFun G b₀ y) (gradientFun G f₀ y)
  have cD : Continuous D := (contMDiff_g_inner_of_smooth_sections G
    ⟨_,gradientFun_smooth G sb⟩ ⟨_,gradientFun_smooth G sf⟩).continuous
  have dp j : d j = D ∘ aV j := by
    funext z
    change ((K (a j)).lim.metric t).inner z (gradientFun _ (u j) z)
      (gradientFun _ (v j) z) = _
    rw [uv,av,← ga j,
      gradientFun_localPull G (aV j) (da j) b₀ z (sb.mdifferentiableAt (by simp)),
      gradientFun_localPull G (aV j) (da j) f₀ z (sf.mdifferentiableAt (by simp)),
      localPullMetric_inner,← (da j).mfderivToContinuousLinearEquiv_coe (by simp)]
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_apply,D]
    rfl
  have sum : (fun y => ∑ k, (bV k).extend (f k) 0 y) = f₀ := by
    funext y
    calc
      _ = ∑ k, (B₀ k).extend (f k) 0 (e y) := Finset.sum_congr rfl fun k _ =>
        closedChart_extend_through_injective_slice (bV k) e (B₀ k) (eb k) (ib k) ie (f k) y
      _ = _ := (recover (e y)).trans (ie.extend_apply f₀ 0 y)
  have incl : support U ⊆ ⋃ k, bV k '' tsupport (f k) := by
    have bound := closedChart_absolute_directional_support_of_finite_sum G bV
      (fun k => (db k).contMDiff.continuous) ib f cf b₀
    let supp (v : V → ℝ) := support (fun y =>
      |G.inner y (gradientFun G b₀ y) (gradientFun G v y)|)
    exact (congrArg supp sum).ge.trans bound
  let W j := (aV j).extend (w j) 0
  have cover y (hy : y ∈ support U) : ∑ j, W j y = 1 := by
    obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp (incl hy)
    calc
      _ = ∑ j, (A₀ j).extend (w j) 0 (e (bV k x)) := Finset.sum_congr rfl fun j _ =>
        closedChart_extend_through_injective_slice (aV j) e (A₀ j) (ea j) (ia j) ie (w j) _
      _ = _ := (congrArg (fun y => ∑ j, (A₀ j).extend (w j) 0 y) (be k x)).trans
        (partition k x hx)
  have piece j y : (A₀ j).extend (fun z => w j z * |d j z|) 0 (e y) = W j y * U y := by
    rw [← closedChart_extend_through_injective_slice (aV j) e (A₀ j) (ea j) (ia j) ie
      (fun z => w j z * |d j z|) y]
    by_cases hit : y ∈ range (aV j)
    · obtain ⟨z,rfl⟩ := hit
      change (aV j).extend (fun x => w j x * |d j x|) (0 : V → ℝ) (aV j z) =
        (aV j).extend (w j) (0 : V → ℝ) (aV j z) * U (aV j z)
      rw [(ia j).extend_apply,(ia j).extend_apply,dp]
      rfl
    · simp only [extend_apply' _ (0 : V → ℝ) _ hit,Pi.zero_apply,W,zero_mul]
  have pointwise z : (∑ j, (A₀ j).extend (fun y => w j y * |d j y|) 0 z) =
      e.extend U 0 z := by
    by_cases hit : z ∈ range e
    · obtain ⟨y,rfl⟩ := hit
      rw [ie.extend_apply]
      calc
        _ = ∑ j, W j y * U y := Finset.sum_congr rfl fun j _ => piece j y
        _ = U y := by
          rw [← Finset.sum_mul]
          by_cases hz : U y = 0
          · rw [hz,mul_zero]
          · rw [cover y hz,one_mul]
    · have out j : z ∉ range (A₀ j) := fun ⟨x,hx⟩ => hit ⟨aV j x,(ae j x).trans hx⟩
      simp only [extend_apply' _ (0 : F.Slice t → ℝ) _ hit,Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [extend_apply' _ (0 : F.Slice t → ℝ) _ (out j),Pi.zero_apply]
  refine ⟨pointwise,?_⟩
  intro μ _
  have itg j : Integrable ((A₀ j).extend (fun y => w j y * |d j y|) 0) μ := by
    let : BorelSpace (K (a j)).lim.Carrier := ⟨rfl⟩
    let : BorelSpace (K (a j)).lim.Carrier := ⟨rfl⟩
    have cd : Continuous (d j) := by rw [dp]; exact cD.comp (da j).contMDiff.continuous
    exact closedKernel_integrable_extended_compact_seed (A₀ j)
      ((K (a j)).lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset (ha j)))
      (fun y => w j y * |d j y|) ((sw j).continuous.mul cd.abs) (cw j).mul_right μ
  rw [← integral_finsetSum _ (fun j _ => itg j)]
  exact integral_congr_ae (.of_forall pointwise)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
