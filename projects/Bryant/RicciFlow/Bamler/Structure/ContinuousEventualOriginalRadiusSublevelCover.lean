/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousOriginalRadiusSublevelCover
import RicciFlow.Bamler.MetricFlow.PointConvergenceTail
import RicciFlow.Bamler.MetricFlow.OriginalSourceReindex

/-! # Continuous covers with eventual original entropy anchors -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The jointly continuous original-radius cover remains valid when the original
entropy anchors hold eventually; the same radius and target are retained. -/
theorem CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ) :
    ∃ r₀ C₀ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ), ∀ q,
    let Y := q.1.1
    let τ₀ : ℝ := q.1.2
    let A : ℝ≥0 := q.2.1.1
    let Tm : ℝ≥0 := q.2.1.2
    let η : ℝ := q.2.2
    r₀ q ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ q ∧
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M i) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (M i))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (T : ℝ) (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
      (_hanchor : ∀ᶠ i in atTop, T - τ₀ ∈ (D i).carrier)
      (_hN : ∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
      (Iinf : Set ℝ) (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected)
      (_hHinf : Finf.IsHConcentrated (bamlerHn n))
      (_hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
        Measure (Finf.Slice t)).support = univ),
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ R : Finf.SpaceTime → ℝ≥0∞,
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, M i),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) →
        T - (Tm : ℝ) - η ^ 2 ∈ Iinf →
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) (r₀ q) →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ q * (r : ℝ) ^ (-(k : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
  classical
  obtain ⟨r₀, C₀, hcover⟩ := h.exists_continuous_originalRadius_sublevel_cover
  refine ⟨r₀, C₀, ?_⟩
  intro q Y τ₀ A Tm η
  refine ⟨(hcover q).1, (hcover q).2.1, ?_⟩
  intro M _ _ _ _ _ _ D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI hHinf hν F μ ν domains full C hconv R hR hpast
    r hr k hk hbase Q
  obtain ⟨N, hNall⟩ := eventually_atTop.1 (hanchor.and hN)
  let shift : ℕ → ℕ := fun i => i + N
  have hs : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  have hanchor' : ∀ i, T - τ₀ ∈ (D (shift i)).carrier :=
    fun i => (hNall (shift i) (Nat.le_add_left N i)).1
  have hN' : ∀ i, -Y ≤ pointedNashEntropy (S (shift i)).base.metric
      (K (shift i)) (T - τ₀) T (pole (shift i)) :=
    fun i => (hNall (shift i) (Nat.le_add_left N i)).2
  let domainsTail : Option ℕ → Set ℝ :=
    fun o => o.elim Iinf (fun i => (D (shift i)).carrier)
  let fullTail : ∀ o, MetricFlow.{u} (domainsTail o) := fun o => match o with
    | none => Finf | some i => F (shift i)
  let Ctail : Correspondence.{u, v} fullTail Iinf := {
    Space := C.Space
    metric := C.metric
    times := fun o => C.times (o.map shift)
    subset_domain := by intro o; cases o <;> exact C.subset_domain _
    subset_ambient := fun o => C.subset_ambient (o.map shift)
    embedding := fun o => match o with
      | none => C.embedding none
      | some i => C.embedding (some (shift i))
    isometry_embedding := by intro o; cases o <;> exact C.isometry_embedding _ }
  have hconv' : ∀ a b : ℝ, Icc a b ⊆ Iinf →
      (∀ᶠ i in atTop, Icc a b ⊆ (D (shift i)).carrier) ∧
      Tendsto (fun i => (Ctail.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some i) none (μ (shift i)) ν ∅) atTop (𝓝 0) := by
    intro a b hab
    refine ⟨hs.eventually (hconv a b hab).1, ?_⟩
    have heq (i : ℕ) : (Ctail.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some i) none (μ (shift i)) ν ∅ =
        (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some (shift i)) none (μ (shift i)) ν ∅ := by
      apply le_antisymm
      · apply le_fDistanceWithin
        intro radius B
        exact fDistanceWithin_le_of_comparison
          ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
            B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
      · apply le_fDistanceWithin
        intro radius B
        exact fDistanceWithin_le_of_comparison
          ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
            B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
    exact ((hconv a b hab).2.comp hs).congr'
      (Eventually.of_forall fun i => (heq i).symm)
  have hR' : ∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
      ∀ (t : ∀ i, (D (shift i)).carrier) (x : ∀ i, M (shift i)),
        Ctail.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ →
        Tendsto (fun i => curvatureRadius (S (shift i)) (x i) (t i))
          atTop (𝓝 (R z)) := by
    intro z hzt t x hpoint
    let yt : ∀ i, (F (i + N)).SpaceTime := fun i => ⟨t i, x i⟩
    let y : ∀ j, (F j).SpaceTime := fun j =>
      if hj : N ≤ j then (Nat.sub_add_cancel hj) ▸ yt (j - N)
      else ⟨⟨T, (hT j).1⟩, pole j⟩
    have hy (i : ℕ) : y (i + N) = yt i := by
      dsimp only [y]
      rw [dite_eq_left (Nat.le_add_left N i)]
      apply eq_of_heq
      have he : HEq (yt (i + N - N)) (yt i) := by
        have hc : ∀ a b, a = b → HEq (yt a) (yt b) := by
          intro a b hab
          cases hab
          rfl
        exact hc _ _ (Nat.add_sub_cancel i N)
      exact (eqRec_heq (φ := fun j => (F j).SpaceTime)
        (Nat.sub_add_cancel (Nat.le_add_left N i)) (yt (i + N - N))).trans he
    have hshift : (C.reindex (Option.map (fun i => i + N))).PointConvergesWithin
        (fun o => match o with | none => z.time | some i => (y (i + N)).time)
        (fun o => match o with | none => z.point | some i => (y (i + N)).point) ∅ := by
      let Ppoint : (∀ i, (F (i + N)).SpaceTime) → Prop := fun ys =>
        (C.reindex (Option.map (fun i => i + N))).PointConvergesWithin
          (fun o => match o with | none => z.time | some i => (ys i).time)
          (fun o => match o with | none => z.point | some i => (ys i).point) ∅
      have hPt : Ppoint yt := ⟨hpoint.1, fun a b hab => hpoint.2 a b hab⟩
      have he : (fun i => y (i + N)) = yt := funext hy
      have hPy : Ppoint (fun i => y (i + N)) := he.symm ▸ hPt
      exact hPy
    have hfull := (pointConvergesWithin_reindex_add_iff C
      (fun o => match o with | none => z.time | some i => (y i).time)
      (fun o => match o with | none => z.point | some i => (y i).point) N).mp hshift
    have hlim := (hR z hzt (fun i => (y i).time) (fun i => (y i).point) hfull).comp hs
    exact hlim.congr' (Eventually.of_forall fun i => by
      change curvatureRadius (S (i + N)) (y (i + N)).point (y (i + N)).time =
        curvatureRadius (S (i + N)) (x i) (t i)
      rw [hy])
  exact (hcover q).2.2 (fun i => M (shift i)) (fun i => D (shift i))
    (fun i => S (shift i)) (fun i => hi (shift i)) (fun i => hregular (shift i))
    (fun i => hf (shift i)) (fun i => K (shift i)) (fun i => hK (shift i))
    T (fun i => hT (shift i)) (fun i => pole (shift i)) hanchor' hN'
    Iinf Finf hTinf pinf hI hHinf hν Ctail hconv' R hR' hpast r hr k hk hbase

end RicciFlow.Bamler.Structure
