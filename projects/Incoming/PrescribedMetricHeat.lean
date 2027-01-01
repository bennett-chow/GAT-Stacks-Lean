/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import PrescribedMetricRows
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointallrows
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocalorder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpropagate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Congruence

/-! # Heat evolution for the supplied incoming solution

Proper-time equality identifies the spatial Laplacian at each interior
time. Thus one may keep the heat operators fixed when replacing the
auxiliary metric family by the prescribed one.
-/

noncomputable section

open Set MeasureTheory ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff BoundedContinuousFunction

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)

variable {T : ℝ}

omit [FiniteDimensional ℂ F] in
/-- The reference time and the whole comparison strip are proper times. -/
theorem prescribed_local_order {h g : ℝ → SmoothRiemannianMetric II V}
    {C : Form F V 2} {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (he : EqOn h g (Ioo 0 T))
    (ho : nativeDiscPointLocalOrder h C T τ) : nativeDiscPointLocalOrder g C T τ := by
  intro s hs K hK hpos
  obtain ⟨a, b, ha, hb, hbound⟩ := ho s hs K hK hpos
  refine ⟨a, b, ha, hb, ?_⟩
  intro t ht
  rw [← he hτ, ← he (show t ∈ Ioo 0 T from ⟨hs.1.trans_le ht.1, ht.2⟩)]
  exact hbound t ht

variable {I : RealTimeInterval}

/-- Every continuous heat path for one family is a heat path for the other.
Only the Laplacian in the interior equation depends on the family. -/
theorem prescribed_continuous_heat {A B : SolutionOn (I := II) (M := V) I}
    (he : EqOn A.family.metric B.family.metric (Ioo 0 T))
    {s : ℝ} (hs : s ∈ Ioo 0 T) {u : ℝ → V → ℝ} (hu : nativeContinuousHeat A s T u) :
    nativeContinuousHeat B s T u := by
  obtain ⟨hc, ⟨v, ⟨hv, hd⟩, huv⟩, hb⟩ := hu
  refine ⟨hc, ⟨v, ⟨hv, ?_⟩, huv⟩, hb⟩
  intro t ht
  rw [← he (show t ∈ Ioo 0 T from ⟨hs.1.trans ht.1, ht.2⟩)]
  exact hd t ht

/-- Apply in either direction, keeping the heat operator and its data fixed. -/
theorem prescribed_heat_evolution {A B : SolutionOn (I := II) (M := V) I}
    (he : EqOn A.family.metric B.family.metric (Ioo 0 T))
    {Q : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ} (hQ : nativeDiscHeatEvolution A T Q) :
    nativeDiscHeatEvolution B T Q := by
  intro s hs f
  exact ⟨prescribed_continuous_heat (A := A) (B := B) he hs (hQ s hs f).1, (hQ s hs f).2⟩

/-- The same test functions propagate with Lipschitz constant one. -/
theorem prescribed_propagation {A B : SolutionOn (I := II) (M := V) I}
    (he : EqOn A.family.metric B.family.metric (Ioo 0 T))
    (hp : nativeDiscPointPropagation A T) : nativeDiscPointPropagation B T := by
  intro s hs f hf u hu huf t ht
  have hu' := prescribed_continuous_heat (A := B) (B := A) he.symm hs hu
  rw [← he hs] at hf
  rw [← he (show t ∈ Ioo 0 T from ⟨hs.1.trans ht.1, ht.2⟩)]
  exact hp s hs f hf u hu' huf t ht

variable [T2Space V] [SigmaCompactSpace V] {N : Type*}
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure II V

/-- All proper fixed-pole measures agree, so the two-time heat identity
keeps the same integrands and measures. -/
theorem prescribed_fixed_pole {h g : ℝ → SmoothRiemannianMetric II V}
    {l : ∀ t, N → Lp ℝ 2 (vol (h t))} {r : ∀ t, N → Lp ℝ 2 (vol (g t))}
    (hr : SameProperRows h g T l r) {a : ℝ} (ha : a ∈ Ioo 0 T) (y : N)
    {Q : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ}
    (hp : nativeFixedPoleHeat a T (fun t => nativeRowMeasure (vol (h t)) (l t y)) Q) :
    nativeFixedPoleHeat a T (fun t => nativeRowMeasure (vol (g t)) (r t y)) Q := by
  have hm (t : ℝ) (ht : t ∈ Ico a T) :
      nativeRowMeasure (vol (h t)) (l t y) = nativeRowMeasure (vol (g t)) (r t y) :=
    hr t ⟨ha.1.trans_le ht.1, ht.2⟩ (fun m k =>
      nativeRowMeasure (vol (h t)) (l t y) = nativeRowMeasure (vol m) (k y)) rfl
  constructor
  · intro t ht
    simpa only [hm t ht] using hp.1 t ht
  intro v hv w hw f
  simpa only [hm v hv, hm w ⟨hv.1.trans hw.1.le, hw.2⟩] using hp.2 v hv w hw f

variable [ConnectedSpace V] [TopologicalSpace N] {W : Type*}

/-- The three heat-row clauses of the incoming application, with the same
rows used for every evolution and every dense family of poles. -/
def ProperHeatRows (A : SolutionOn (I := II) (M := V) I) (T : ℝ)
    (q : W → N) (j : W → V) (p : V → N)
    (l : ∀ s, N → Lp ℝ 2 (vol (A.family.metric s))) : Prop :=
  let ν := fun s => vol (A.family.metric s)
  (∀ Q, nativeDiscHeatEvolution A T Q →
    (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q j T (Q s) (l s) ∧
      ∀ k, nativeDiscRowTrace (ν s) q j T (Q s) k → k = l s) ∧
    ∀ a ∈ Ioo 0 T, ∀ y,
      nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
  (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := (A.family.metric s).toPseudoMetricSpace
    nativeDiscPointProbability (ν s) q j T (Q s) (l s) ∧ nativeDiscPointDualGap (ν s) (l s)) ∧
  ∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := (A.family.metric s).toPseudoMetricSpace
    nativeDiscPointAllRows (ν s) p T (Q s) (l s) ∧
    ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |Q s t f y - Q s t f x| ≤
      Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * (riemannianEDistOf (A.family.metric t) x y).toReal

/-- Transfer all three clauses using a single choice of transported rows. -/
theorem prescribed_heat_rows {A B : SolutionOn (I := II) (M := V) I}
    {q : W → N} {j : W → V} {p : V → N}
    {l : ∀ t, N → Lp ℝ 2 (vol (A.family.metric t))}
    {r : ∀ t, N → Lp ℝ 2 (vol (B.family.metric t))}
    (he : EqOn A.family.metric B.family.metric (Ioo 0 T))
    (hr : SameProperRows A.family.metric B.family.metric T l r)
    (hh : ProperHeatRows A T q j p l) : ProperHeatRows B T q j p r := by
  have hback (Q) (hQ : nativeDiscHeatEvolution B T Q) :=
    prescribed_heat_evolution (A := B) (B := A) he.symm hQ
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨htr, hp⟩ := hh.1 Q (hback Q hQ)
    refine ⟨?_, fun a ha y => prescribed_fixed_pole hr ha y (hp a ha y)⟩
    intro s hs
    exact hr s hs (fun m k =>
      nativeDiscRowTrace (vol m) q j T (Q s) k ∧
      ∀ z, nativeDiscRowTrace (vol m) q j T (Q s) z → z = k) (htr s hs)
  · intro Q hQ s hs
    exact hr s hs (fun m k =>
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace V := m.toPseudoMetricSpace
      nativeDiscPointProbability (vol m) q j T (Q s) k ∧ nativeDiscPointDualGap (vol m) k)
      (hh.2.1 Q (hback Q hQ) s hs)
  intro Q hQ s hs
  obtain ⟨ha, hest⟩ := hh.2.2 Q (hback Q hQ) s hs
  refine ⟨hr s hs (fun m k =>
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := m.toPseudoMetricSpace
    nativeDiscPointAllRows (vol m) p T (Q s) k) ha, ?_⟩
  intro f t ht
  rw [← he (show t ∈ Ioo 0 T from ⟨hs.1.trans ht.1, ht.2⟩)]
  exact hest f t ht

end MMPCheck

end
