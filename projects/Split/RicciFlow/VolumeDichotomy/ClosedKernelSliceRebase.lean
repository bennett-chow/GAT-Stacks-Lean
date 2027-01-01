/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedSliceScaling
import RicciFlow.VolumeDichotomy.TangentKernelBallScaling
import RicciFlow.VolumeDichotomy.AncientClosedHeatLimit

/-! Actual full smooth slices of rebased closed-kernel source rows. The
isometries use the native intrinsic-support inclusion and the exact native
length scaling, with no source-slice realization supplied as a hypothesis. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The full native closed-source slice before its original pole is exactly
its genuine Riemannian slice; no completeness or support hypothesis is added. -/
def closedPoleFullSliceIsometry {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (s : (closedPoleSlab n h hh).carrier) (hs : (s : ℝ) < h) :
    letI := (closedPoleHeatPair hh n g hg p).flow.metric s
    (closedPoleHeatPair hh n g hg p).flow.Slice s ≃ᵢ RiemannianSlice (g s) :=
  superRicciFlowHeatKernelPairSliceIsometry ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
    (hg.isSuperRicciFlowOn.mono interior_subset)
    (isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) p s hs

/-- The native source/smooth-slice identification preserves actual manifold
coordinates. -/
@[simp] theorem closedPoleFullSliceIsometry_coordinates {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (s : (closedPoleSlab n h hh).carrier) (hs : (s : ℝ) < h)
    (x : (closedPoleHeatPair hh n g hg p).flow.Slice s) :
    (RiemannianSlice.ofManifold (g s)).symm (closedPoleFullSliceIsometry hh n g hg p s hs x) =
      x.val := rfl

/-- A true rebased and rescaled closed-kernel source slice is the complete
closed Riemannian slice of its exact normalized ordinary Ricci-flow metric. -/
def rebasedClosedFullSliceIsometry {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (b : (closedPoleHeatPair hh n g hg p).times) (hb : (b : ℝ) < h)
    (z : (closedPoleHeatPair hh n g hg p).flow.Slice b)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedPoleHeatPair hh n g hg p).flow.rescaledPointedPair b z c).times) :
    ((closedPoleHeatPair hh n g hg p).flow.rescaledPointedPair b z c).flow.Slice s ≃ᵢ
      RiemannianSlice (rescaledMetricFamily g ((c : ℝ)^2) (sq_scale_pos (c := c)) b s) := by
  let P := closedPoleHeatPair hh n g hg p
  let u := rescaledPointedOldTime P.flow b z c s
  let t : P.times := ⟨u,u.property.1⟩
  have ht : (t : ℝ) < h := u.property.2.trans hb
  let e : P.flow.supportFlow.Slice t ≃ᵢ RiemannianSlice (g t) :=
    (intrinsicSupportSliceIsometry P.flow t (P.sliceSupport_eq_univ t)).symm.trans
    (closedPoleFullSliceIsometry hh n g hg p t ht)
  have hclock : (t : ℝ) = (b : ℝ)+(s : ℝ)/(c : ℝ)^2 := by
    change ((s : ℝ)-(-((c : ℝ)^2*b)))/(c : ℝ)^2 = _
    rw [sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']
    exact add_comm _ _
  have he := (ScaledMetric.congr c e).trans (scaledRiemannianSliceIsometry (g t) c)
  refine {
    toEquiv := he.toEquiv.trans ((RiemannianSlice.ofManifold _).symm.trans
      (RiemannianSlice.ofManifold _))
    isometry_toFun := ?_ }
  intro x y
  have hxy := he.isometry_toFun.edist_eq x y
  change riemannianEDistOf (rescaledMetricFamily g ((c : ℝ)^2) _ b s)
    ((RiemannianSlice.ofManifold _).symm (he x))
    ((RiemannianSlice.ofManifold _).symm (he y)) = _
  change riemannianEDistOf (scaleMetric ((c : ℝ)^2) _ (g t))
    ((RiemannianSlice.ofManifold _).symm (he x))
    ((RiemannianSlice.ofManifold _).symm (he y)) = _ at hxy
  have hmet : rescaledMetricFamily g ((c : ℝ)^2) (sq_scale_pos (c := c)) b s =
      scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c)) (g t) := by
    simp only [rescaledMetricFamily,hclock]
  rw [hmet]
  exact hxy

end RicciFlow.VolumeDichotomy
