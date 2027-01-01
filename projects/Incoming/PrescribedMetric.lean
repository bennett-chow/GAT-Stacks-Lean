/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import KltFrameMetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcommonlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropermove
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource

/-! # The supplied incoming metric on the regular locus

The native frame specifies an inner product in two slots. The identity is
only imposed for positive proper times. This distinction matters when we
pull the metric back along the open immersion, since transport is defined
for all real times.
-/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)

variable {T : ℝ}

/-- In the affine gauge the potential is the old scalar minus (a + t b).
Only the resulting function is differentiated. -/
theorem prescribed_metric_eqOn {h g : ℝ → SmoothRiemannianMetric II V}
    {A B : Form F V 2} {H K : V → V → ℝ}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯}
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        A + t • (T⁻¹ • (B - A)) + manifoldDdc J (φ t) (φ t).contMDiff)
    {ψ : ℝ → V → ℝ} {a b : V → ℝ}
    (hφ : ∀ t ∈ Ioo 0 T, ∀ y, ψ t y - a y - t * b y = φ t y)
    (hh : ∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace II x,
      (h t).inner x v w = localDdc (fun y =>
        (1 - t / T) * (H x y - a y) + t / T * (K x y - (a y + T * b y)) + ψ t y)
          x v (J x w)) :
    EqOn h g (Ioo 0 T) := by
  intro t ht
  have hT : T ≠ 0 := (ht.1.trans ht.2).ne'
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hf : (fun y => (1 - t / T) * (H x y - a y) +
      t / T * (K x y - (a y + T * b y)) + ψ t y) =
      (fun y => (1 - t / T) * H x y + t / T * K x y + φ t y) := by
    funext y
    rw [← hφ t ht y]
    field_simp
    ring
  rw [hh t ht x v w, hf]
  exact klt_levi_pair ha hb (hg t ht).1 (hg t ht).2 x v w

/-- Direct specialization to the two zero functions used in KltFrame. -/
theorem prescribed_metric_zero {h g : ℝ → SmoothRiemannianMetric II V}
    {A B : Form F V 2} {H K : V → V → ℝ}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯}
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        A + t • (T⁻¹ • (B - A)) + manifoldDdc J (φ t) (φ t).contMDiff)
    (hh : ∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace II x,
      (h t).inner x v w = localDdc (fun y =>
        (1 - t / T) * (H x y - 0) + t / T * (K x y - (0 + T * 0)) + φ t y)
          x v (J x w)) :
    EqOn h g (Ioo 0 T) :=
  prescribed_metric_eqOn ha hb hg (ψ := fun t y => φ t y) (a := 0) (b := 0)
    (by intro t _ y; simp) hh

section Proper

variable [T2Space V] [SigmaCompactSpace V]

/-- The volume lower bound on a strip keeps its original constant. -/
theorem prescribed_proper_compact {h g : ℝ → SmoothRiemannianMetric II V}
    [PreconnectedSpace V] (he : EqOn h g (Ioo 0 T))
    (hc : nativeDiscPointProperCompact h T) : nativeDiscPointProperCompact g T := by
  intro a ha
  obtain ⟨c, hc', hv⟩ := hc a ha
  refine ⟨c, hc', ?_⟩
  intro t ht
  rw [← he (show t ∈ Ioo 0 T from ⟨ha.1.trans_le ht.1, ht.2⟩)]
  exact hv t ht

/-- Pull back the supplied family on the entire time line, using the same open
immersion. On each proper slice the old and new pullbacks agree, preserving
the completion isometry and the identity of pushed-forward volume measures. -/
theorem prescribed_transport {h g : ℝ → SmoothRiemannianMetric II V}
    [ConnectedSpace V]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [ConnectedSpace U]
    {j : U → V} {f : ℝ → SmoothRiemannianMetric II U}
    (hj : nativeDiscPointForward F j) (he : EqOn h g (Ioo 0 T))
    (ht : nativeDiscPointTransport j h f) (hc : nativeDiscPointProperCompact f T)
    (hm : nativeDiscPointProperMove j f h T) :
    ∃ f', nativeDiscPointTransport j g f' ∧ EqOn f f' (Ioo 0 T) ∧
      nativeDiscPointProperCompact f' T ∧ nativeDiscPointProperMove j f' g T := by
  obtain ⟨f', ht', _⟩ := native_disc_marking_pointtransport F j hj g
  have hf : EqOn f f' (Ioo 0 T) := by
    intro t htime
    have hi := ht t
    rw [he htime] at hi
    apply SmoothRiemannianMetric.ext_inner
    exact fun x v w => (hi x v w).trans (ht' t x v w).symm
  refine ⟨f', ht', hf, prescribed_proper_compact hf hc,
    prescribed_proper_compact he hm.1, ?_⟩
  intro t htime
  rw [← hf htime, ← he htime]
  exact hm.2 t htime

end Proper

omit [FiniteDimensional ℂ F] in
/-- Smooth convergence, including the derivative bounds on every closed-left
strip, depends only on the proper values. Apply this on the larger open. -/
theorem prescribed_smooth_limit {h g : ℝ → SmoothRiemannianMetric II V}
    {k : SmoothRiemannianMetric II V}
    (hT : 0 < T) (he : EqOn h g (Ioo 0 T)) (hl : nativeDiscPointLimit h k T) :
    nativeDiscPointLimit g k T := by
  constructor
  · intro x v w
    apply (hl.1 x v w).congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [he ht]
  intro x
  constructor
  · intro m
    obtain ⟨hconv, hrate⟩ := (hl.2 x).1 m
    constructor
    · apply hconv.congr_inseparable
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      intro y _
      apply Inseparable.of_eq
      rw [he ht]
    intro S hS hsub a ha
    obtain ⟨C, hC, hbound⟩ := hrate S hS hsub a ha
    refine ⟨C, hC, ?_⟩
    intro t ht
    dsimp only
    rw [← he (show t ∈ Ioo 0 T from ⟨ha.1.trans_le ht.1, ht.2⟩)]
    exact hbound t ht
  intro S hS hsub a ha
  obtain ⟨C, hC, hbound⟩ := (hl.2 x).2 S hS hsub a ha
  refine ⟨C, hC, ?_⟩
  intro t ht
  dsimp only
  rw [← he (show t ∈ Ioo 0 T from ⟨ha.1.trans_le ht.1, ht.2⟩)]
  exact hbound t ht

variable [T2Space V]

/-- Both directions are needed to retain uniqueness of the terminal metric. -/
theorem prescribed_metric_limit {h g : ℝ → SmoothRiemannianMetric II V}
    {O : TopologicalSpace.Opens V}
    {k : SmoothRiemannianMetric II O} (hT : 0 < T) (he : EqOn h g (Ioo 0 T)) :
    nativeDiscPointMetricLimit h T O k ↔ nativeDiscPointMetricLimit g T O k := by
  constructor
  · intro hl y u v
    apply (hl y u v).congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    rw [he ht]
  intro hl y u v
  apply (hl y u v).congr'
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  rw [he ht]

variable [ConnectedSpace V] {N : Type*} [TopologicalSpace N]

/-- The source completion retains the same inclusion and algebraic map. -/
theorem prescribed_source {h g : ℝ → SmoothRiemannianMetric II V}
    {Y : Type*} [TopologicalSpace Y] {p : V → Y} {r : Y → N}
    (he : EqOn h g (Ioo 0 T)) (hs : nativeDiscPointSource h T p r) :
    nativeDiscPointSource g T p r := by
  intro t ht
  rw [← he ht]
  exact hs t ht

/-- Transfer the marked estimates, the sharp distortion and the gap limit
with the very same terminal homeomorphism and gap functions. -/
theorem prescribed_joint {h g : ℝ → SmoothRiemannianMetric II V}
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {p : V → N} {e : X ≃ₜ N} {G : ℝ → N → N → ℝ}
    (hT : 0 < T) (he : EqOn h g (Ioo 0 T)) (hj : nativeDiscPointJoint h T p e G) :
    nativeDiscPointJoint g T p e G := by
  refine ⟨hj.1, ?_⟩
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hT, hj.2 ε hε] with t ht hslice
  -- The Nonempty proof used by ghDist also depends on the varying metric.
  -- Abstract the whole slice so that its instances vary with it.
  let P (b : SmoothRiemannianMetric II V) : Prop :=
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := b.toPseudoMetricSpace
    let Z := UniformSpace.Completion V
    letI : Nonempty Z := Nonempty.map (fun x : V => (x : Z)) inferInstance
    ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
    ∃ m : Z → N, Continuous m ∧ (∀ x : V, m x = p x) ∧ Function.Surjective m ∧
      (∀ u : Z → N, Continuous u → (∀ x : V, u x = p x) → u = m) ∧
      let err := fun a c => |dist a c - dist (e.symm (m a)) (e.symm (m c))|
      let E := sSup {r : ℝ | ∃ a c, err a c = r}
      (∃ a c, E = err a c) ∧ E < ε ∧ (∀ a c, err a c ≤ E) ∧
        GromovHausdorff.ghDist Z X ≤ E / 2 ∧ (∀ x, Metric.diam (m ⁻¹' {x}) ≤ E) ∧
        ∀ a c, |dist a c - G t (m a) (m c)| < ε
  exact (congrArg P (he ht)).mp hslice

/-- Keep the original row data and terminal realization. Only the metric
argument of the joint estimate changes. -/
theorem prescribed_common_limit {h g : ℝ → SmoothRiemannianMetric II V}
    [MeasurableSpace V]
    {W Z : Type*} [MetricSpace Z] {p : V → N} {G : ℝ → N → N → ℝ}
    {μ : ℝ → Measure V} {l : ∀ s, N → Lp ℝ 2 (μ s)} {j : W → Z} {q : W → N}
    (hT : 0 < T) (he : EqOn h g (Ioo 0 T))
    (hl : nativeDiscPointCommonLimit h T p G μ l j q) :
    nativeDiscPointCommonLimit g T p G μ l j q := by
  obtain ⟨hc, hn, e, hej, hu, hd, hconv, ho, hj, hv, hiso⟩ := hl
  exact ⟨hc, hn, e, hej, hu, hd, hconv, ho, prescribed_joint hT he hj, hv, hiso⟩

end MMPCheck

end
