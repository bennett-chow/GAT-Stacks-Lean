/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.BoundedGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit

/-! # Curvature derivative estimates through the last slice

On a sequence of closed manifolds a global curvature bound on a closed time
interval bounds every spatial curvature derivative after any positive waiting
time. A backward interval ending at the observation time has a fixed length, so
the same Shi constants work at the last time and everywhere on the shorter slab.
-/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- A positive waiting time gives bounds uniform in the point, time and sequence
index, including the right endpoint. The order of the derivative is arbitrary. -/
theorem exists_curvDerivBounds_on_terminalInterval
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    {t₀ a b K : ℝ} (hwait : t₀ < a) (hK : 0 < K)
    (hcarrier : Icc t₀ b ⊆ X.D.carrier) (hregular : Ioo t₀ b ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc t₀ b → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ i m t, t ∈ Icc a b →
      ∀ x : (X.term i).M, curvDerivNorm m ((X.term i).S.base.metric t) x ≤ C m := by
  let δ := a - t₀
  have hδ : 0 < δ := sub_pos.mpr hwait
  let C : ℕ → ℝ := fun m =>
    shiLocalUniformBound (Module.finrank ℝ E) m (K * (δ / 4))
      ((1 / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * δ))) *
          Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (δ / 4)))) *
        K / Real.sqrt (δ / 4) ^ m
  refine ⟨C, fun m => div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
    (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro i m t ht x
  let : CompactSpace (X.term i).M := hcompact i
  have hstart : t₀ ≤ t - δ := by dsimp [δ]; linarith [ht.1]
  have hsub : Icc (t - δ) t ⊆ Icc t₀ b := Icc_subset_Icc hstart ht.2
  have hreg : Ioo (t - δ) t ⊆ Ioo t₀ b := Ioo_subset_Ioo hstart ht.2
  have hball := (Geometry.Metric.isClosed_riemannianClosedBallOf
    ((X.term i).S.base.metric t) x 1).isCompact
  have hshi := shi_curvDerivNorm_on_terminal_ball (X.term i).S (X.term i).isSolution
    (a := t - δ) (b := t) (by linarith) hK zero_lt_one (hsub.trans hcarrier)
    (hreg.trans hregular) x hball
    (fun s hs y _ => hcurv i s (hsub hs) y) m t
    ⟨by linarith, le_rfl⟩ x (by
      rw [riemannianClosedBallOf, mem_ofPred_eq, riemannianEDistOf_self]
      exact bot_le)
  simpa only [show t - (t - δ) = δ by ring] using hshi

/-- The metrics at the terminal time have bounded geometry in the sense of the
pointed metric compactness theorem. The derivative bounds use only earlier times. -/
noncomputable def boundedGeometry_at_terminalTime
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    {t₀ b K : ℝ} (ht : t₀ < b) (hK : 0 < K)
    (hcarrier : Icc t₀ b ⊆ X.D.carrier) (hregular : Ioo t₀ b ⊆ X.D.regular)
    (hcompact : ∀ i, CompactSpace (X.term i).M)
    (hcurv : ∀ i t, t ∈ Icc t₀ b → ∀ x, (X.term i).rmNormSq t x ≤ K ^ 2) :
    SeqBoundedGeometry (I := I) (X.atTime b) :=
  let bounds := exists_curvDerivBounds_on_terminalInterval X ht hK hcarrier hregular
    hcompact hcurv
  { C := Classical.choose bounds
    nonneg := (Classical.choose_spec bounds).1
    bound := fun i m => (Classical.choose_spec bounds).2 i m b (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) }

end DifferentialGeometry.CheegerGromovCompactness

end

/-! # The record rescalings on a common backward interval

For a given window of length `A`, omit the finite prefix for which the original
Ricci flow need not extend that far back in the new units. The record bounds
scalar curvature on the whole preceding interval. Nonnegative Ricci curvature
in dimension three then bounds the full curvature, in exactly the norm used
by pointed compactness.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open Bundle Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {T : ℝ} (hT : 0 < T) {g₀ : SmoothRiemannianMetric I M}
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)
  (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : ∀ j ≥ N, A ≤ hamiltonBlowupScale P Q j * Q.time j)

include hD hN in
omit [SigmaCompactSpace M] in
private theorem recordWindowSubset (i : ℕ) :
    let j := N + i
    let D := parabolicInterval P.D (Q.time j) (hamiltonBlowupScale P Q j) (hsel.2.2.1 j)
    Icc (-A) 0 ⊆ D.carrier ∧ Ioo (-A) 0 ⊆ D.regular := by
  let j := N + i
  have hwindow := hN j (Nat.le_add_right N i)
  have hscale := hsel.1 j
  have ht := hsel.2.2.1 j
  rw [hD] at ht
  have htT : Q.time j < T := ht.2
  constructor
  · intro s hs
    rw [parabolicInterval_carrier, hD]
    change 0 ≤ Q.time j + s / hamiltonBlowupScale P Q j ∧
      Q.time j + s / hamiltonBlowupScale P Q j < T
    have hlo : -(Q.time j) ≤ s / hamiltonBlowupScale P Q j :=
      (le_div_iff₀ hscale).mpr (by linarith [hs.1])
    have hhi := div_nonpos_of_nonpos_of_nonneg hs.2 hscale.le
    constructor <;> linarith
  · intro s hs
    rw [parabolicInterval_regular, hD]
    change 0 < Q.time j + s / hamiltonBlowupScale P Q j ∧
      Q.time j + s / hamiltonBlowupScale P Q j < T
    have hlo : -(Q.time j) < s / hamiltonBlowupScale P Q j :=
      (lt_div_iff₀ hscale).mpr (by linarith [hs.1])
    have hhi := div_neg_of_neg_of_pos hs.2 hscale
    constructor <;> linarith

/-- The pointed sequence on the common interval `[-A,0]`. Its `i`-th member is
the actual parabolic rescaling at record `N + i`, marked at that record point. -/
def recordFlowSeq : PointedFlowSeq.{u, v, w} I where
  D := RealTimeInterval.closed (-A) 0 (neg_nonpos.mpr hA.le)
  term i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := Q.point (N + i)
    S := (hamiltonRescaledSolution P Q hsel (N + i)).timeRestrict _
    isSolution := isSolutionOn_timeRestrict
      (parabolicSolution_isSolutionOn P.S P.isSmooth.isSolution _ _ (hsel.1 _) (hsel.2.2.1 _))
      (recordWindowSubset hT P hD Q hsel A N hN i).1
      (recordWindowSubset hT P hD Q hsel A N hN i).2 }

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- The scalar curvature at the marked point is exactly one in the new units. -/
theorem recordFlowSeq_marked_scalar_one (i : ℕ) :
    let F := (recordFlowSeq hT P hD Q hsel A hA N hN).term i
    F.S.scalar 0 F.basepoint = 1 := by
  change (hamiltonRescaledSolution P Q hsel (N + i)).scalar 0 (Q.point (N + i)) = 1
  rw [hamiltonRescaledSolution, parabolicSolution_scalar]
  exact hsel.2.2.2.2.1 (N + i)

/-- The squared norm of the full curvature of every rescaled flow is at most
`100²` at every point of every slice in the common closed window. -/
theorem recordFlowSeq_curvature_bound
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]
    (hM : isClosedThreeManifold (I := I) (M := M)) (hpos : positiveRicciMetric g₀) :
    ∀ i s, s ∈ Icc (-A) 0 → ∀ x, ((recordFlowSeq hT P hD Q hsel A hA N hN).term i).rmNormSq s x
      ≤ (100 : ℝ) ^ 2 := by
  have hric := hamilton_rescaled_ricci_nonnegative hT hM g₀ hpos P hD Q hsel
  have hrm := hamilton_rescaled_curvature_bound hM g₀ P Q hsel hric
  intro i s hs x
  change M at x
  let j := N + i
  let scale := hamiltonBlowupScale P Q j
  have hscale : 0 < scale := hsel.1 j
  have htime : -(scale * Q.time j) ≤ s := (neg_le_neg (hN j (Nat.le_add_right N i))).trans hs.1
  have hold := hrm j s x htime hs.2
  change Tensor0SBundle.normSq0S (I := I) ((hamiltonRescaledSolution P Q hsel j).base.metric s)
    x 4 ((hamiltonRescaledSolution P Q hsel j).base.rm04 s x) ≤ (100 : ℝ) ^ 2
  refine (parabolicRmNormSq (I := I) P.S (Q.time j) scale hscale (hsel.2.2.1 j) s x).le.trans ?_
  change scale⁻¹ ^ 2 * hamiltonRiemannNormSq P (hamiltonRescaledTime P Q j s) x ≤ (100 : ℝ) ^ 2
  calc
    _ ≤ scale⁻¹ ^ 2 * (100 ^ 2 * scale ^ 2) :=
      mul_le_mul_of_nonneg_left hold (sq_nonneg _)
    _ = _ := by field_simp [ne_of_gt hscale]

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end

/-! # The marked injectivity bound for Hamilton’s record rescalings

A common lower volume bound for balls in the rescaled terminal metrics follows from
Perelman’s noncollapsing theorem. Cheeger–Gromov–Taylor then supplies one injectivity
radius at the marked points along a tail of the original sequence of records.
-/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Geometry.Riemannian.NormalCoordinates Geometry.Riemannian.Exponential
open scoped _root_.Manifold ContDiff ENNReal

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
/-- Below the intrinsic injectivity radius the exponential map is injective on the
open ball measured with the metric on the tangent space. -/
theorem HasInjRadiusAt.injOn_tangentBall
    {P : PointedRiemannianManifold.{u, v, w} I} {p : P.M} {ρ r : ℝ}
    (h : HasInjRadiusAt P p ρ) (hc : MetricComplete P) (hr : r < ρ) :
    Set.InjOn (expMap (I := I) P.metric p) {v | Real.sqrt (P.metric.inner p v v) < r} := by
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) := P.riemBundle
  let _ : (x : P.M) → InnerProductSpace ℝ (TangentSpace I x) := P.riemInner
  let _ : IsContinuousRiemannianBundle E (fun x : P.M => TangentSpace I x) := P.riemBundle_cont
  let _ : EMetricSpace P.M := P.emetricSpace
  let _ : CompleteSpace P.M := MetricComplete.complete P hc
  let hEnorm (x : P.M) (v : TangentSpace I x) :
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
    with_unfolding_all
      exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm P.metric x v
  let F := normalFrame (I := I) P.metric p
  intro v hv w hw hEq
  obtain ⟨z, rfl⟩ := F.surjective v
  obtain ⟨q, rfl⟩ := F.surjective w
  apply congrArg F
  apply h.injOn_ball hc hr
  · simpa only [F, Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hv
  · simpa only [F, Set.mem_ofPred_eq, normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hw
  · change intrinsicFramedExp P.metric hEnorm p z = intrinsicFramedExp P.metric hEnorm p q
    rw [intrinsicFrame_apply, intrinsicFrame_apply,
      ← expMap_eq_expMapIntrinsic (I := I) P.metric hEnorm p]
    exact hEq

end DifferentialGeometry.CheegerGromovCompactness

end

/-! # Volume and injectivity at every center of Hamilton's record slices -/

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) g₀)
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  (hpos : positiveRicciMetric g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
  (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)

/-- A ball on the terminal slice of the specified scalar record, with its
center chosen independently of the scalar maximum. -/
def recordBallAt (i : ℕ) (y : M) (r : ℝ) (hr : 0 < r) :
    Perelman.FlowMetricBall (hamiltonRescaledSolution P Q hsel i)
      (hamiltonRescaledInitialTime P Q hsel i) :=
  {center := y, radius := r, radius_pos := hr}

omit [SigmaCompactSpace M] in
include hD in
private theorem small_record_ball_bounds (i : ℕ) (y : M) {r : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1 / 10) (hwindow : 1 ≤ hamiltonBlowupScale P Q i * Q.time i)
    (hcurv : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x : M,
      Perelman.FlowMetricBall.rmNormSq (hamiltonRescaledSolution P Q hsel i) s x ≤ (100 : ℝ) ^ 2) :
    (recordBallAt P Q hsel i y r hr).IsRmControlled := by
  have ht := hsel.2.2.1 i
  rw [hD] at ht
  have hscale := hsel.1 i
  have hr₂ : r ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
  have htimes {s : ℝ} (hs : s ∈ Icc (0 - r ^ 2) 0) : s ∈ Icc (-1 : ℝ) 0 :=
    ⟨by linarith only [hs.1, hr₂], hs.2⟩
  constructor
  · intro s hs
    have hwin := htimes hs
    rw [parabolicInterval_carrier, hD]
    change 0 ≤ Q.time i + s / hamiltonBlowupScale P Q i ∧
      Q.time i + s / hamiltonBlowupScale P Q i < T
    have hlo : -(Q.time i) ≤ s / hamiltonBlowupScale P Q i :=
      (le_div_iff₀ hscale).mpr (by linarith only [hwindow, hwin.1])
    have hhi := div_nonpos_of_nonpos_of_nonneg hwin.2 hscale.le
    exact ⟨by linarith only [hlo], by linarith only [hhi, show Q.time i < T from ht.2]⟩
  · intro s hs x _
    change r ^ 4 * _ ≤ 1
    calc
      _ ≤ r ^ 4 * (100 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcurv s (htimes hs) x) (pow_nonneg hr.le _)
      _ ≤ (1 / 10 : ℝ) ^ 4 * 100 ^ 2 := by gcongr
      _ = 1 := by norm_num

omit [SigmaCompactSpace M] in
include hD hsel in
private theorem record_start_for_uniform_balls :
    ∃ N : ℕ, ∀ i ≥ N, 1 ≤ hamiltonBlowupScale P Q i * Q.time i ∧
      1 ≤ hamiltonBlowupScale P Q i := by
  obtain ⟨N, hN⟩ := hsel.2.2.2.1 (max 1 T)
  refine ⟨N, fun i hi => ⟨(le_max_left _ _).trans (hN i hi), ?_⟩⟩
  have ht := hsel.2.2.1 i
  rw [hD] at ht
  have hx := (le_max_right _ _).trans (hN i hi)
  by_contra! hq
  have hl := mul_lt_mul_of_pos_right hq (hsel.2.1 i)
  linarith only [hl, hx, show Q.time i < T from ht.2]

include hM hpos hD in
/-- At every sufficiently late record, one coefficient works for every center
and every test radius at most one tenth. Both the full parabolic curvature
test and the three-dimensional volume bound hold on each of these balls. -/
theorem all_record_centers_small_balls :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, (∀ i ≥ N, 1 ≤ hamiltonBlowupScale P Q i * Q.time i) ∧
      ∀ i ≥ N, ∀ (y : M) (r : ℝ) (hr : 0 < r), r ≤ 1 / 10 →
        (recordBallAt P Q hsel i y r hr).IsRmControlled ∧
          (recordBallAt P Q hsel i y r hr).IsKappaNoncollapsed κ := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  have hsol := P.isSmooth.isSolution
  have hnlc : Perelman.NoLocalCollapsing P.S 1 := by
    have H (D : RealTimeInterval) (h : D = RealTimeInterval.closedOpen 0 T hT)
        (S : SolutionOn (I := I) (M := M) D) (hs : IsSolutionOn S) :
        Perelman.NoLocalCollapsing S 1 := by
      subst D
      exact Perelman.no_local_open hT S hs hM.2.2.2 zero_lt_one
    exact H P.D hD P.S hsol
  obtain ⟨κ, hκ, hvol⟩ := hnlc
  obtain ⟨N, hN⟩ := record_start_for_uniform_balls P hT hD Q hsel
  have hw (i : ℕ) (hi : N ≤ i) := (hN i hi).1
  refine ⟨κ, hκ, N, hw, ?_⟩
  intro i hi y r hr hr₁
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  let i := N + j
  have hcurv := recordFlowSeq_curvature_bound hT P hD Q hsel 1 zero_lt_one N hw hM hpos j
  have hB := small_record_ball_bounds P hT hD Q hsel i y hr hr₁ (hw i hi) hcurv
  have hs := Perelman.parabolic_noncollapse P.S (Q.time i) (hamiltonBlowupScale P Q i)
    (hsel.1 i) (hsel.2.2.1 i) κ 1 hvol
  have hscale : 1 ≤ √(hamiltonBlowupScale P Q i) := Real.one_le_sqrt.mpr ((hN i hi).2)
  have hrscale : r ≤ √(hamiltonBlowupScale P Q i) * 1 := by linarith only [hr₁, hscale]
  exact ⟨hB, hs.2 (hamiltonRescaledInitialTime P Q hsel i) (recordBallAt P Q hsel i y r hr)
    hrscale hB⟩
-- End of all_record_centers_small_balls

include hM hpos hD in
/-- All centers and all radii through one have a common three-dimensional
lower volume ratio on one tail of the normalized scalar records. -/
theorem all_record_centers_volume :
    ∃ v : ℝ, 0 < v ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ (y : M) (a : ℝ) (ha : 0 < a), a ≤ 1 →
      ENNReal.ofReal (v * a ^ 3) ≤ (recordBallAt P Q hsel i y a ha).volume := by
  obtain ⟨κ, hκ, N, _, hballs⟩ := all_record_centers_small_balls P hT hM hpos hD Q hsel
  refine ⟨κ / 1000, by positivity, N, ?_⟩
  intro i hi y a ha ha₁
  have hr : 0 < a / 10 := by positivity
  let B := recordBallAt P Q hsel i y (a / 10) hr
  let C := recordBallAt P Q hsel i y a ha
  have hv := (hballs i hi y (a / 10) hr (by linarith only [ha₁])).2.2
  change ENNReal.ofReal κ * (ENNReal.ofReal (a / 10)) ^ Module.finrank ℝ E ≤ B.volume at hv
  rw [hM.2.2.2] at hv
  have hsubset : B.Nested C := by
    intro z hz
    exact lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (show a / 10 ≤ a by linarith only [ha]))
  have hrw : (κ / 1000) * a ^ 3 = κ * (a / 10) ^ 3 := by ring
  rw [hrw, ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le]
  exact hv.trans (Perelman.FlowMetricBall.volume_mono hsubset)
-- End of all_record_centers_volume

/-- The same radius works at every center. A hypothetical sequence of worse
centers can itself be used as the marked sequence in the volume-to-injectivity estimate. -/
private theorem uniform_source_injectivity [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    (X : PointedFlowSeq.{u, v, w} I) (hz : 0 ∈ X.D.carrier)
    (hc : SeqMetricComplete (X.atZero (I := I)))
    (hn : ∀ i, ConnectedSpace (X.term i).M) (hg : SeqBoundedGeometry (X.atZero (I := I)))
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hballs : ∀ (i : ℕ) (x : (X.term i).M),
      let B : Perelman.FlowMetricBall (X.term i).S ⟨0, hz⟩ := ⟨x, r, hr⟩
      B.IsRmControlled (I := I) ∧ B.IsKappaNoncollapsed (I := I) κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : ℕ) (x : (X.term i).M),
      HasInjRadiusAt ((X.atZero (I := I)).obj i) x ρ := by
  by_contra! hbad
  have hpos (n : ℕ) : 0 < 1 / (n + 1 : ℝ) := by positivity
  choose f z hf using fun n => hbad _ (hpos n)
  let Y : PointedFlowSeq.{u, v, w} I :=
    {D := X.D, term := fun n => { X.term (f n) with basepoint := z n }}
  let V : FlowNoncollapsingScale Y := ⟨hz, κ, hκ, r, hr⟩
  have hc' : SeqMetricComplete (Y.atZero (I := I)) := ⟨fun i => hc.complete (f i)⟩
  have hg' : SeqBoundedGeometry (Y.atZero (I := I)) :=
    ⟨hg.C, hg.nonneg, fun i k => hg.bound (f i) k⟩
  have hvol : IsFlowNoncollapsingScaleBound V :=
    ⟨fun i => (hballs (f i) (z i)).1, fun i => (hballs (f i) (z i)).2⟩
  let h := flowInjOfVol Y hc' (fun i => hn (f i)) hg' V hvol
  obtain ⟨n, hnρ⟩ := exists_nat_one_div_lt h.pos
  apply hf n
  exact ⟨hpos n, fun hcomp => (ENNReal.ofReal_le_ofReal hnρ.le).trans ((h.bound n).2 hcomp)⟩

include hM hpos hD in
/-- There is one intrinsic injectivity radius on the whole terminal slice
at every sufficiently late record. The formal metric is the scalar-normalized
time-zero metric, and the same bound holds at a center varying with the record. -/
theorem all_record_centers_injectivity :
    letI : I.Boundaryless := hM.2.2.1
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ (N : ℕ) (hN : ∀ i ≥ N, 1 ≤ hamiltonBlowupScale P Q i * Q.time i),
      ∀ (j : ℕ) (y : M), HasInjRadiusAt
        (((recordFlowSeq hT P hD Q hsel 1 zero_lt_one N hN).atZero (I := I)).obj j) y ρ := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨κ, hκ, N, hN, hballs⟩ := all_record_centers_small_balls P hT hM hpos hD Q hsel
  let X := recordFlowSeq hT P hD Q hsel 1 zero_lt_one N hN
  have hc : SeqMetricComplete (X.atZero (I := I)) := by
    refine ⟨fun i => ?_⟩
    change MetricComplete ((X.term i).atTime (I := I) 0)
    dsimp only [MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term i).M ?_ ?_
    with_unfolding_all exact hM.1
  have hcurv := recordFlowSeq_curvature_bound hT P hD Q hsel 1 zero_lt_one N hN hM hpos
  have hg : SeqBoundedGeometry (X.atZero (I := I)) :=
    boundedGeometry_at_terminalTime X (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 100)
      (fun _ ht => ht) (fun _ ht => ht) (fun _ => hM.1) hcurv
  have hb (i : ℕ) (y : (X.term i).M) :
      let B : Perelman.FlowMetricBall (X.term i).S ⟨0, ⟨by norm_num, le_rfl⟩⟩ :=
        ⟨y, 1 / 10, by norm_num⟩
      B.IsRmControlled (I := I) ∧ B.IsKappaNoncollapsed (I := I) κ := by
    obtain ⟨_, hvol⟩ := hballs (N + i) (Nat.le_add_right N i) y (1 / 10) (by norm_num) le_rfl
    refine ⟨⟨?_, ?_⟩, hvol⟩
    · intro s hs
      change s ∈ Icc (-(1 : ℝ)) 0
      change s ∈ Icc (0 - (1 / 10 : ℝ) ^ 2) 0 at hs
      exact ⟨by linarith only [hs.1], hs.2⟩
    · intro s hs x _
      change s ∈ Icc (0 - (1 / 10 : ℝ) ^ 2) 0 at hs
      have htime : s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [hs.1], hs.2⟩
      change (1 / 10 : ℝ) ^ 4 * (X.term i).rmNormSq s x ≤ 1
      calc
        _ ≤ (1 / 10 : ℝ) ^ 4 * 100 ^ 2 :=
          mul_le_mul_of_nonneg_left (hcurv i s htime x) (by positivity)
        _ = _ := by norm_num
  obtain ⟨ρ, hρ, h⟩ := uniform_source_injectivity X _ hc (fun _ => hM.2.1) hg hκ
    (by norm_num : (0 : ℝ) < 1 / 10) hb
  exact ⟨ρ, hρ, N, hN, h⟩
-- End of all_record_centers_injectivity

include hM hpos hD in
/-- A single open tangent-ball radius works for the exponential map at every
point of the original manifold on every sufficiently late record metric. -/
theorem eventually_all_record_centers_exp_injective :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ y : M,
      let g := (hamiltonRescaledSolution P Q hsel i).base.metric 0
      Set.InjOn (Geometry.Riemannian.Exponential.expMap (I := I) g y)
        {v | √(g.inner y v v) < r} := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨ρ, hρ, N, hN, h⟩ := all_record_centers_injectivity P hT hM hpos hD Q hsel
  refine ⟨ρ / 2, half_pos hρ, N, ?_⟩
  intro i hi y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  let X := recordFlowSeq hT P hD Q hsel 1 zero_lt_one N hN
  have hc : MetricComplete ((X.atZero (I := I)).obj j) := by
    change MetricComplete ((X.term j).atTime (I := I) 0)
    dsimp only [MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term j).M ?_ ?_
    with_unfolding_all exact hM.1
  exact (h j y).injOn_tangentBall hc (half_lt_self hρ)
-- End of eventually_all_record_centers_exp_injective

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end
