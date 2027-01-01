import RicciFlow.VolumeDichotomy.CenteredPotentialLine
import RicciFlow.VolumeDichotomy.SectionalEvolutionNativeFrames
import RicciFlow.VolumeDichotomy.SectionalEvolutionFactorFrames
import RicciFlow.VolumeDichotomy.SectionalMinimumInFactor
import RicciFlow.VolumeDichotomy.LocalScalarCompactness
import RicciFlow.VolumeDichotomy.SectionalEvolutionProductSign

/-! The actual common centered potential line closes the local normalized
minimum argument. Frames, Hodge limits and the three-factor operator are derived
from that line and smooth metric convergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem exists_hodge_frame_at_equal_point
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) (V : ∀ y, TangentSpace 𝓘(ℝ, E) y)
    (x y : N) (hxy : x = y) (b : Fin 4 → TangentSpace 𝓘(ℝ, E) y)
    (hfirst : b 0 = V y)
    (hON : ∀ i j, G.inner y (b i) (b j) = if i = j then 1 else 0) :
    ∃ b' : Fin 4 → TangentSpace 𝓘(ℝ, E) x,
      b' 0 = V x ∧ (∀ i j, G.inner x (b' i) (b' j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix G x (fun i => b' i.succ) =
        pointwiseHorizontalHodgeMatrix G y (fun i => b i.succ) := by
  subst y
  exact ⟨b, hfirst, hON, rfl⟩

namespace CenteredPotentialLine

/-- At every positive-scalar point the common potential normal produces an
actual horizontal Hodge matrix whose scalar normalization is in the original
shrinker cluster set. -/
theorem realized_hodge
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : ℕ → M) {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h) (hsmall : h < m / 4)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n)))
      x (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c)
    {s : ℝ} (hs : s ∈ Ioo (-L.a) L.a) (y : c.domain.M) (hy : y ∈ L.U)
    (hpos : 0 < metricScalarAt (c.flow.base.metric s) y) :
    ∃ b₀ : Fin 4 → TangentSpace 𝓘(ℝ, E) y,
      b₀ 0 = L.V y ∧
      (∀ i j, (c.flow.base.metric s).inner y (b₀ i) (b₀ j) = if i = j then 1 else 0) ∧
      (metricScalarAt (c.flow.base.metric s) y)⁻¹ •
        pointwiseHorizontalHodgeMatrix (c.flow.base.metric s) y (fun i => b₀ i.succ) ∈
          horizontalSectionalLimits g f := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsc : s ∈ Icc (-h) h := ⟨by linarith [L.le_chart, hs.1], by linarith [L.le_chart, hs.2]⟩
  let G := fun n => c.rowMetric hn (L.seq n) s
  let U := fun n => c.rowPotential hn (L.seq n) s
  have hmetric : MetricCInfConvergenceOnCompacts G (c.flow.base.metric s) c.domain.metric :=
    (c.metricConvergence hsc).comp_subseq L.strict
  obtain ⟨b, b₀, k, hfirst, hON, hk, hb, hbfirst, hbON, hmatrix⟩ :=
    exists_eventually_adapted_frame_hodge_subsequence G (c.flow.base.metric s) c.domain.metric
      hmetric y hdim (fun n => potentialUnitNormal (G n) (U n) y) (L.V y)
      (L.eventually_unit hs hy) (L.normal s hs y hy)
  refine ⟨b₀, hbfirst, hbON, ?_⟩
  apply centeredChart_normalized_hodge_mem_horizontalSectionalLimits hn x hm hfloor hh hsmall
    hf hq c (L.seq ∘ k) (L.strict.comp hk) hsc y (fun n => b (k n)) _ hpos
  · obtain ⟨C, hC⟩ := L.bounded s hs y hy
    exact ⟨C, hk.tendsto_atTop.eventually hC⟩
  · exact Eventually.of_forall (fun n i j => hON (k n) i j)
  · exact hk.tendsto_atTop.eventually hfirst
  · exact hmatrix

/-- The prescribed minimizing matrices survive both chart and frame extraction;
the limiting orthonormal frame starts with the actual common potential normal. -/
theorem center_hodge_eq
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Tendsto (fun n => (p n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (p n).center) atTop atTop)
    {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (p n).scalar_pos)
      (fun n => (p n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c) :
    ∃ b₀ : Fin 4 → TangentSpace 𝓘(ℝ, E) c.domain.basepoint,
      b₀ 0 = L.V c.domain.basepoint ∧
      (∀ i j, (c.flow.base.metric 0).inner c.domain.basepoint (b₀ i) (b₀ j) =
        if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix (c.flow.base.metric 0) c.domain.basepoint
        (fun i => b₀ i.succ) = D := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos], L.a_pos⟩
  obtain ⟨b, hON, hfirst, hmatrix⟩ := centeredChart_preserves_minimizing_frames hn p hD hf c
  let G := fun n => c.rowMetric hn (L.seq n) 0
  have heq : (fun n => b (L.seq n) 0) =ᶠ[atTop]
      (fun n => potentialUnitNormal (G n) (c.rowPotential hn (L.seq n) 0)
        c.domain.basepoint) := L.strict.tendsto_atTop.eventually hfirst
  have hnormal : Tendsto (fun n => b (L.seq n) 0) atTop (𝓝 (L.V c.domain.basepoint)) :=
    (L.normal 0 h0 _ L.center).congr' heq.symm
  have hmetric : MetricCInfConvergenceOnCompacts G (c.flow.base.metric 0) c.domain.metric :=
    (c.metricConvergence (show (0 : ℝ) ∈ Icc (-h) h from ⟨by linarith, hh.le⟩)).comp_subseq L.strict
  obtain ⟨b₀, k, hk, hb, hbfirst, hbON, hB⟩ :=
    exists_native_hodge_subsequence_of_given_adapted_frames G (c.flow.base.metric 0)
      c.domain.metric hmetric c.domain.basepoint (fun n i => b (L.seq n) i)
      (fun n => hON (L.seq n)) _ hnormal
  refine ⟨b₀, hbfirst, hbON, ?_⟩
  exact tendsto_nhds_unique hB (hmatrix.comp (L.strict.comp hk).tendsto_atTop)

/-- The minimizing center identity at an equal point, without exposing
transport casts to the local product argument. -/
theorem center_hodge_eq_at
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Tendsto (fun n => (p n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (p n).center) atTop atTop)
    {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (p n).scalar_pos)
      (fun n => (p n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c)
    (y : c.domain.M) (hy : y = c.domain.basepoint) :
    ∃ b : Fin 4 → TangentSpace 𝓘(ℝ, E) y,
      b 0 = L.V y ∧
      (∀ i j, (c.flow.base.metric 0).inner y (b i) (b j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix (c.flow.base.metric 0) y (fun i => b i.succ) = D := by
  obtain ⟨b₀, hfirst, hON, hmatrix⟩ := L.center_hodge_eq hn p hD hf hh c
  obtain ⟨b, hfirst', hON', hmatrix'⟩ := exists_hodge_frame_at_equal_point (E := E)
    (N := c.domain.M) (c.flow.base.metric 0) (fun y => L.V y) y c.domain.basepoint
    hy b₀ hfirst hON
  exact ⟨b, hfirst', hON', hmatrix'.trans hmatrix⟩

end CenteredPotentialLine
-- Keep concrete perpendicular-model metrics opaque in the final generic application.
set_option backward.isDefEq.respectTransparency true in
/-- A genuine common centered line rules out a negative global normalized
horizontal minimum. The three-dimensional local PDE test is produced by the
actual product chart and its factor solution. -/
theorem nonnegative_horizontal_minimum_of_centeredPotentialLine
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (p n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (p n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center) atTop (𝓝 0))
    {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (p n).center)
    (hh : 0 < h) (hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (p n).scalar_pos)
      (fun n => (p n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c)
    (hmin : ∀ A ∈ horizontalSectionalLimits g f,
      2 * minimumRayleighQuotient3 D ≤ 2 * minimumRayleighQuotient3 A) :
    0 ≤ 2 * minimumRayleighQuotient3 D := by
  have h0 : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos], L.a_pos⟩
  have hcenterWitness := L.center_hodge_eq_at (E := E) (M := M) hn p hD hf hh c
  have hrealized (s : ℝ) := L.realized_hodge (E := E) (M := M) hn hdim
    (fun n => (p n).center) hm hfloor hh hsmall hf hq c (s := s)
  have hJ : Ioo (-L.a) L.a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro s hs
    change -h < s ∧ s < h
    constructor <;> linarith [L.le_chart, hs.1, hs.2]
  obtain ⟨hdimP, K, O, p₀, z₀, φ, hφ, F, hF, hcenter, himage, hprod, hvert⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h0 hJ
      c.domain.basepoint L.open_U L.center L.V L.unit L.parallel L.dual
  let P := perpSpace (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let J := perpModel (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let _ : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial, fun _ => ⟨k,rfl⟩⟩⟩
  apply nonnegative_of_product_chart_realizations
    (E := P) (F := E) (I := J) (J := 𝓘(ℝ, E)) (N := K) (M := c.domain.M)
    h0 F hF hdimP (fun t => c.flow.family.metric t) O φ hφ hprod
    (fun y => L.V y) hvert p₀ z₀ c.domain.basepoint hcenter himage
    (horizontalSectionalLimits g f) D hmin
  · exact c.scalar_basepoint_eq_one hn (fun n => (p n).scalar_pos) ⟨by linarith, hh.le⟩
  · exact hcenterWitness
  · exact fun s hs y hy hpos => hrealized s hs y hy hpos

/-- The remaining producer at the local-to-sign boundary: a genuine common
centered potential line in every chosen admissible two-sided compactness chart. -/
def CenteredPotentialLineExtractionStatement (hn : normalizedGradientRicciSoliton g f) : Prop :=
  ∀ (x : ℕ → M) (m : ℝ) (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (h r R : ℝ) (hh : 0 < h) (_hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n)))
      x (-h) h (by linarith) r R),
    Tendsto (fun n => f (x n)) atTop atTop →
    Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0) →
    Nonempty (CenteredPotentialLine hn c)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All actual limiting horizontal curvature operators are nonnegative once
common centered potential lines are extracted. The analytic inputs are exactly
those used to construct the scalar compactness charts and compact cluster set. -/
theorem horizontalSectionalLimits_posSemidef_of_centeredPotentialLines
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hline : CenteredPotentialLineExtractionStatement hn)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) : B.PosSemidef := by
  by_contra hbad
  obtain ⟨D, _hDmem, p, hf, hq, hD, hneg, hmin⟩ :=
    exists_negative_horizontal_minimum_of_zero_avr hn hdim hzero κ hcompare hreg hexclude hB hbad
  obtain ⟨m, hm, hfloor, h, r, R, hh, hsmall, _hr, _hR, ⟨c⟩⟩ :=
    exists_twoSided_scalar_chart_of_zero_avr hn hdim hzero κ hcompare hreg hexclude hvol
      (fun n => (p n).center) hf hq
  obtain ⟨L⟩ := hline (fun n => (p n).center) m hm (fun n => hfloor (p n).center)
    h r R hh hsmall c hf hq
  have hnonneg := nonnegative_horizontal_minimum_of_centeredPotentialLine hn hdim p hD hf hq
    hm (fun n => hfloor (p n).center) hh hsmall c L hmin
  exact (not_lt_of_ge hnonneg) hneg

end RicciFlow.VolumeDichotomy
