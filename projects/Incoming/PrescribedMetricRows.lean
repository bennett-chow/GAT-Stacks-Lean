/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import PrescribedMetric
import PrescribedMetricGaps

/-! # The same heat rows for the prescribed volume measures

Changing the metric family changes the types of the rows. At each positive
proper time we identify the metric and the row together. This also identifies
the completed gap functions on the entire proper interval.
-/

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F V N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

variable {T : ℝ}

/-- Every property of a proper metric together with its entire family of
rows over the terminal poles passes to the corresponding supplied slice. -/
def SameProperRows (h g : ℝ → SmoothRiemannianMetric II V) (T : ℝ)
    (l : ∀ t, N → Lp ℝ 2 (vol (h t))) (r : ∀ t, N → Lp ℝ 2 (vol (g t))) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ P : ∀ m : SmoothRiemannianMetric II V, (N → Lp ℝ 2 (vol m)) → Prop,
    P (h t) (l t) → P (g t) (r t)

/-- Transport the rows together with the volume on each proper slice.
The arbitrary zero extension is never used in a heat equation or limit. -/
theorem prescribed_rows {h g : ℝ → SmoothRiemannianMetric II V}
    (he : EqOn h g (Ioo 0 T)) (l : ∀ t, N → Lp ℝ 2 (vol (h t))) :
    ∃ r, SameProperRows h g T l r := by
  classical
  have one (m m' : SmoothRiemannianMetric II V) (hm : m = m')
      (k : N → Lp ℝ 2 (vol m)) :
      ∃ k' : N → Lp ℝ 2 (vol m'),
        ∀ P : ∀ b : SmoothRiemannianMetric II V, (N → Lp ℝ 2 (vol b)) → Prop,
          P m k → P m' k' := by
    subst m'
    exact ⟨k, fun _ hk => hk⟩
  choose r hr using fun t (ht : t ∈ Ioo 0 T) => one (h t) (g t) (he ht) (l t)
  refine ⟨fun t => if ht : t ∈ Ioo 0 T then r t ht else 0, ?_⟩
  intro t ht
  dsimp only
  rw [dite_eq_left ht]
  exact hr t ht

/-- Both the sharp bound and its moving-pole consequence hold for the
transported rows, even when the indexing sequence starts outside (0,T). -/
theorem prescribed_row_variation {h g : ℝ → SmoothRiemannianMetric II V}
    {l : ∀ t, N → Lp ℝ 2 (vol (h t))} {r : ∀ t, N → Lp ℝ 2 (vol (g t))}
    (hr : SameProperRows h g T l r)
    {D : N → N → ℝ} (hv : nativeDiscPointRowVariation (fun t => vol (h t)) l T D) :
    nativeDiscPointRowVariation (fun t => vol (g t)) r T D := by
  have hi (t : ℝ) (ht : t ∈ Ioo 0 T) (y z : N) :
      (∫ x, |l t y x - l t z x| ∂vol (h t)) = ∫ x, |r t y x - r t z x| ∂vol (g t) :=
    hr t ht (fun m k =>
      (∫ x, |l t y x - l t z x| ∂vol (h t)) = ∫ x, |k y x - k z x| ∂vol m) rfl
  constructor
  · intro t ht y z
    rw [← hi t ht y z]
    exact hv.1 t ht y z
  intro s y z hs hd
  apply (hv.2 s y z hs hd).congr'
  filter_upwards [hs] with i hi'
  exact hi _ hi' _ _

variable [ConnectedSpace V]

/-- The completed gap of two rows uses the metric of their own source time. -/
def properRowGap (m : SmoothRiemannianMetric II V) (k : N → Lp ℝ 2 (vol m)) (y z : N) : ℝ :=
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := m.toPseudoMetricSpace
  nativeDiscCompletedGap (nativeRowMeasure (vol m) (k y)) (nativeRowMeasure (vol m) (k z))

/-- The two families of completed gaps coincide at every proper time. -/
theorem prescribed_row_gap {h g : ℝ → SmoothRiemannianMetric II V}
    {l : ∀ t, N → Lp ℝ 2 (vol (h t))} {r : ∀ t, N → Lp ℝ 2 (vol (g t))}
    (hr : SameProperRows h g T l r) :
    EqOn (fun t => properRowGap (h t) (l t)) (fun t => properRowGap (g t) (r t))
      (Ioo 0 T) :=
  fun t ht => hr t ht (fun m k => properRowGap (h t) (l t) = properRowGap m k) rfl

/-- Use the prescribed metric, its own volumes, the transported rows and
their completed gaps simultaneously. The original terminal homeomorphism
witnesses the joint estimate. Every other marked realization is compared
by the native common-limit theorem. -/
theorem prescribed_row_limit {h g : ℝ → SmoothRiemannianMetric II V}
    {l : ∀ t, N → Lp ℝ 2 (vol (h t))} {r : ∀ t, N → Lp ℝ 2 (vol (g t))}
    [TopologicalSpace N]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {p : V → N} {e : X ≃ₜ N}
    (hT : 0 < T) (he : EqOn h g (Ioo 0 T)) (hr : SameProperRows h g T l r)
    (hj : nativeDiscPointJoint h T p e (fun t => properRowGap (h t) (l t)))
    (ho : nativeDiscPointOrdered T (fun t => properRowGap (h t) (l t))
      (fun y z => dist (e.symm y) (e.symm z)))
    (hv : nativeDiscPointRowVariation (fun t => vol (h t)) l T
      (fun y z => dist (e.symm y) (e.symm z))) :
    let G := fun t => properRowGap (g t) (r t)
    let μ := fun t => vol (g t)
    nativeDiscPointJoint g T p e G ∧
    nativeDiscPointRowVariation μ r T (fun y z => dist (e.symm y) (e.symm z)) ∧
    ∀ {W Z : Type*} [MetricSpace Z] (j : W → Z) (q : W → N),
      nativeDiscMarkedLimit j q T G → nativeDiscPointCommonLimit g T p G μ r j q := by
  intro G μ
  have heq := prescribed_row_gap hr
  have hj' := prescribed_gap_joint hT heq (prescribed_joint hT he hj)
  have hv' := prescribed_row_variation hr hv
  exact ⟨hj', hv', native_disc_marking_pointcommonlimit g T p e G μ r hj'
    (prescribed_gap_ordered heq ho) hv'⟩

end MMPCheck

end
