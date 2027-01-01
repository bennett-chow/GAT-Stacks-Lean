/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure
import RicciFlow.Bamler.Transport.Neighborhoods

/-!
# Actual transport neighborhoods on arbitrary time intervals

All distances use the same interval kernel and the metric at the actual
common source time. Closed restrictions give exact preimages, provided
that the neighborhood's source lies in the closed restriction. No compact
slab containing an arbitrary set of spacetime points is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Transport

/-- A spacetime point at an admitted time of the given time set. -/
abbrev TimePoint (M : Type*) (J : Set ℝ) := M × J

/-- Inclusion of time sets gives the actual identity embedding on spatial
points and time values. It also embeds every admitted closed slab. -/
def timePointEmbedding {M : Type*} {V J : Set ℝ} (hsub : V ⊆ J) :
    TimePoint M V ↪ TimePoint M J where
  toFun p := ⟨p.1, ⟨p.2.1, hsub p.2.2⟩⟩
  inj' := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun z : TimePoint M J => z.1) h
    · apply Subtype.ext
      exact congrArg (fun z : TimePoint M J => z.2.1) h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The ordinary neighborhood on the actual time set, with its spatial metric
frozen at the center time and both numerical time faces closed. -/
def ordinaryNeighborhoodOn (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (p : TimePoint M J) (A Tminus Tplus : ℝ) : Set (TimePoint M J) :=
  {q | p.2.1 - Tminus ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + Tplus ∧
    (riemannianEDistOf (g p.2.1) p.1 q.1).toReal < A}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [PreconnectedSpace M] in
/-- Restricting the ordinary neighborhood changes neither its metric nor its faces. -/
theorem ordinaryNeighborhoodOn_preimage
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {a b : ℝ}
    (hsub : Icc a b ⊆ J) (p : SlabPoint M a b) (A Tminus Tplus : ℝ) :
    timePointEmbedding hsub ⁻¹'
      ordinaryNeighborhoodOn g (timePointEmbedding hsub p) A Tminus Tplus =
      ordinaryNeighborhood g p A Tminus Tplus := rfl

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
  (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)

/-- The actual finite W1 distance at a common admitted source time. -/
def distanceAtOn (p q : TimePoint M J) {s : ℝ}
    (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) : ℝ :=
  (riemannianWassersteinOne (g s)
    (conjugateKernelProbabilityOn g K hK hJ hs p.2.2 hsp p.1)
    (conjugateKernelProbabilityOn g K hK hJ hs q.2.2 hsq q.1)).toReal

/-- The interval neighborhood has strict spatial and closed numerical
time bounds, with both poles and its common source in the actual time set. -/
def transportNeighborhoodOn (p : TimePoint M J) (A Tminus Tplus : ℝ) :
    Set (TimePoint M J) :=
  {q | ∃ (hs : p.2.1 - Tminus ∈ J) (hsp : p.2.1 - Tminus ≤ p.2.1)
      (hsq : p.2.1 - Tminus ≤ q.2.1),
    q.2.1 ≤ p.2.1 + Tplus ∧ distanceAtOn g K hK hJ p q hs hsp hsq < A}

/-- The interval P* ball uses the original squared-radius time durations. -/
def transportBallOn (p : TimePoint M J) (r : ℝ) : Set (TimePoint M J) :=
  transportNeighborhoodOn g K hK hJ p r (r ^ 2) (r ^ 2)

/-- Equal actual probabilities have zero transport distance. -/
theorem distanceAtOn_self (p : TimePoint M J) {s : ℝ}
    (hs : s ∈ J) (hsp : s ≤ p.2.1) :
    distanceAtOn g K hK hJ p p hs hsp hsp = 0 := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  change (ProbabilityMeasure.wassersteinOne _ _).toReal = 0
  rw [ProbabilityMeasure.wassersteinOne_self, ENNReal.toReal_zero]

/-- At its own source time the actual distance is the Riemannian
distance between the Dirac poles, even for a singleton time interval. -/
theorem distanceAtOn_same_time (p q : TimePoint M J) (ht : q.2.1 = p.2.1) :
    distanceAtOn g K hK hJ p q p.2.2 le_rfl (le_of_eq ht.symm) =
      (riemannianEDistOf (g p.2.1) p.1 q.1).toReal := by
  rcases p with ⟨x, ⟨t, htJ⟩⟩
  rcases q with ⟨y, ⟨u, huJ⟩⟩
  dsimp at ht
  subst u
  simp only [distanceAtOn, conjugateKernelProbabilityOn_self,
    riemannianWassersteinOne_dirac_dirac]

/-- Every positive-radius ball with an admitted past face contains its
own center. No future endpoint admission is imposed. -/
theorem mem_transportBallOn_self (p : TimePoint M J) {r : ℝ}
    (hr : 0 < r) (hpast : p.2.1 - r ^ 2 ∈ J) :
    p ∈ transportBallOn g K hK hJ p r := by
  refine ⟨hpast, sub_le_self _ (sq_nonneg r), sub_le_self _ (sq_nonneg r),
    le_add_of_nonneg_right (sq_nonneg r), ?_⟩
  simpa only [distanceAtOn_self] using hr

/-- Interval and closed-slab distances are exactly equal for the same
K, actual source metric and admitted poles; no limiting argument occurs. -/
theorem distanceAtOn_eq_distanceAt
    {a b : ℝ} (hsub : Icc a b ⊆ J) (hKclosed : IsEvolvingHeatKernel g a b K)
    (p q : SlabPoint M a b) {s : ℝ} (has : a ≤ s)
    (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) :
    distanceAtOn g K hK hJ (timePointEmbedding hsub p) (timePointEmbedding hsub q)
        (hsub ⟨has, hsp.trans p.2.2.2⟩) hsp hsq =
      distanceAt g K hKclosed p q has hsp hsq := rfl

/-- A closed restriction gives the exact neighborhood preimage when its
earlier face is admitted. This hypothesis cannot be discarded: a global
neighborhood may otherwise use kernel values earlier than the closed slab. -/
theorem transportNeighborhoodOn_preimage
    {a b : ℝ} (hsub : Icc a b ⊆ J) (hKclosed : IsEvolvingHeatKernel g a b K)
    (p : SlabPoint M a b) (A Tminus Tplus : ℝ) (hpast : a ≤ p.2.1 - Tminus) :
    timePointEmbedding hsub ⁻¹'
        transportNeighborhoodOn g K hK hJ (timePointEmbedding hsub p) A Tminus Tplus =
      transportNeighborhood g K hKclosed p A Tminus Tplus := by
  ext q
  constructor
  · rintro ⟨_, hsp, hsq, ht, hd⟩
    exact ⟨hpast, hsp, hsq, ht, hd⟩
  · rintro ⟨has, hsp, hsq, ht, hd⟩
    exact ⟨hsub ⟨has, hsp.trans p.2.2.2⟩, hsp, hsq, ht, hd⟩

/-- The same exact preimage identity for P* balls, with the actual past
face and the same squared-radius durations. -/
theorem transportBallOn_preimage
    {a b : ℝ} (hsub : Icc a b ⊆ J) (hKclosed : IsEvolvingHeatKernel g a b K)
    (p : SlabPoint M a b) (r : ℝ) (hpast : a ≤ p.2.1 - r ^ 2) :
    timePointEmbedding hsub ⁻¹' transportBallOn g K hK hJ (timePointEmbedding hsub p) r =
      transportBall g K hKclosed p r :=
  transportNeighborhoodOn_preimage g K hK hJ hsub hKclosed p r (r ^ 2) (r ^ 2) hpast

end RicciFlow.Bamler.Transport
