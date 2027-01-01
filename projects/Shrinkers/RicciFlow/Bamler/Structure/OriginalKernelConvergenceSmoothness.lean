/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalSequenceSmoothness
import RicciFlow.Bamler.MetricFlow.WaitingPointLocalization
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence
import RicciFlow.Bamler.MetricFlow.SupportPointSelection
import RicciFlow.Bamler.MetricFlow.TerminalPointConvergence
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
/-! # Smoothness from original kernel convergence and curvature radius

IIIv2 Section15 Claim Cl_rrm_RRstar_conv_a, original-geometry engine.
The actual waiting window, support points and noncollapsing volume floor are
derived. The returned correspondence is the canonical source-support restriction.
The separate full source-Setting and endpoint correspondence gates remain open.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology

universe u v
namespace Bamler.MetricFlow.Correspondence
private theorem canonicalSupportCorrespondence {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ C : Correspondence.{u, v} full A,
    ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) A,
      HEq C' (C.restrictSourceSupport μ) ∧ C'.times = C.times ∧
      ∀ (T : ∀ o, (P o).times) (xInf : Pinf.flow.Slice (T none))
        (x : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (T (some k)))
        (J : Set ℝ),
        C'.PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => x k) J ↔
        C.PointConvergesWithin T
          (fun o => match o with | none => xInf | some k => (x k).val) J := by
  intro domains P full C
  obtain ⟨C', heC, ht, _, hp⟩ := exists_restrictSourceSupport_pairConvergence Pinf F μ C
  exact ⟨C', heC, ht, hp⟩
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
private theorem compatibilityOfConcentration {D : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (D o)) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) : RegularPartsCompatible P :=
  fun o => RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      (hH o))

private theorem canonicalSupportPointSelection {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
      | none => Pinf
      | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full A) (tInf : Pinf.times) (t : ∀ k, D k)
      (xInf : Pinf.flow.Slice tInf) (x : ∀ k, (F k).Slice (t k)) (J : Set ℝ),
      C.PointConvergesWithin (fun o => match o with | none => tInf | some k => t k)
        (fun o => match o with | none => xInf | some k => x k) J →
      (∀ᶠ k in atTop, x k ∈
        ((μ k).probability (t k) : Measure ((F k).Slice (t k))).support) →
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) A,
        HEq C' (C.restrictSourceSupport μ) ∧
        ∃ z : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (t k),
          (∀ᶠ k in atTop, (z k).val = x k) ∧
          C'.PointConvergesWithin (fun o => match o with | none => tInf | some k => t k)
            (fun o => match o with | none => xInf | some k => z k) J := by
  intro domains P full C tInf t xInf x J hx hsupp
  let T : ∀ o, (P o).times := fun o => match o with | none => tInf | some k => t k
  obtain ⟨z, hz, hzc⟩ := C.exists_sourceSupport_pointConvergesWithin_of_eventually_mem
    μ T xInf x J hx hsupp
  obtain ⟨C', heC, _, hpoint⟩ := canonicalSupportCorrespondence Pinf F μ C
  refine ⟨C', heC, z, hz, ?_⟩
  exact (hpoint T xInf z J).mpr
    ((C.restrictSourceSupport_pointConvergesWithin_iff μ T xInf z J).mp hzc)

private theorem originalLocalizedSupportData
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (hiInf : Pinf.times.OrdConnected)
    (hleftInf : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    {H : ℝ≥0} (hHInf : Pinf.flow.IsHConcentrated H)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow)
    (hi : ∀ k, OrdConnected (D k))
    {T τ₀ : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k) T) (hτ₀ : 0 < τ₀)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ D k)
    (hincl : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ D k)
    (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, (F k).Slice ⟨T, (hT k).1⟩)
    (t : ∀ k, D k) (x : ∀ k, (F k).Slice (t k)) (ht : (xInf.time : ℝ) < T)
    (hsupport : ∀ k, ∀ (s : D k), (s : ℝ) < T →
      (Measure.support ((μ k |>.probability s) : Measure ((F k).Slice s))) = univ) :
    let sources : ∀ k, MetricFlowPair.{u} (D k) :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => D k)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    let top : ∀ o, IsGreatest (P o).times T :=
      fun o => match o with | none => hTInf | some k => hT k
    let pole : ∀ o, (full o).Slice ⟨T, (top o).1⟩ :=
      fun o => match o with | none => pInf | some k => p k
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full Pinf.times,
      ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times) (fun _ => subset_rfl)
        (fullConjugate fun o => (full o).conjugateHeatKernelOfGreatest (top o) (pole o)) ∅ →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times,
        HEq C' (C.restrictSourceSupport μ) ∧
        ∃ (a : ℝ) (A m δ : ℝ≥0)
          (z : ∀ k, (sources k).flow.Slice (t k)),
          0 < δ ∧ a < (xInf.time : ℝ) ∧ a ≤ T - m - 2 * δ ∧ (δ : ℝ) ≤ τ₀ ∧ a ≤ T - τ₀ ∧
          (∀ᶠ k in atTop, Icc a T ⊆ D k) ∧ (∀ᶠ k in atTop, (z k).val = x k) ∧
          C'.PointConvergesWithin (fun o => (y o).time)
            (fun o => match o with | none => xInf.point | some k => z k) ∅ ∧
          ∀ᶠ k in atTop, ∃ hb : T - m ∈ D k,
            y (some k) ∈ (F k).parabolicNeighborhood ⟨⟨T, (hT k).1⟩, p k⟩ A m 0 hb := by
  intro sources domains P full top pole y C hconv hy
  have hsupp : ∀ᶠ k in atTop, x k ∈
      (μ k |>.probability (t k) : Measure ((F k).Slice (t k))).support := by
    filter_upwards [hy.1.eventually (eventually_lt_nhds ht)] with k hk
    have hfull := hsupport k (t k) hk
    exact Set.eq_univ_iff_forall.mp hfull (x k)
  have hpts := by
    as_aux_lemma =>
      exact canonicalSupportPointSelection Pinf F μ C
        xInf.time t xInf.point x ∅ hy hsupp
  let C' := hpts.choose
  have heC := hpts.choose_spec.1
  let z := hpts.choose_spec.2.choose
  have hz := hpts.choose_spec.2.choose_spec.1
  have hzc := hpts.choose_spec.2.choose_spec.2
  have hall : ∀ o, (P o).times.OrdConnected := by
    intro o
    cases o with
    | none => exact hiInf
    | some k => exact hi k
  have hterminal : C.PointConvergesWithin (fun o => ⟨T, (top o).1⟩) pole ∅ := by
    as_aux_lemma =>
      exact C.pointConvergesWithin_of_terminalKernel_converges top pole hconv
  have hlocal := by
    as_aux_lemma =>
      exact exists_waiting_parabolic_localization (C := C)
        (fun _ _ hh => by rw [sdiff_eq_empty.mpr hh]; simp)
        hall hleftInf hHInf top hτ₀ hanchor hincl pole y hterminal hy ht
  let a := hlocal.choose
  let A := hlocal.choose_spec.choose
  let m := hlocal.choose_spec.choose_spec.choose
  let δ := hlocal.choose_spec.choose_spec.choose_spec.choose
  have hd := hlocal.choose_spec.choose_spec.choose_spec.choose_spec
  have hδ := hd.2.1
  have hat := hd.2.2.1
  have hwait := hd.2.2.2.1
  have hδτ := hd.2.2.2.2.1
  have haτ := hd.2.2.2.2.2.1
  have hslab := hd.2.2.2.2.2.2.1
  have hmem := hd.2.2.2.2.2.2.2
  exact ⟨C', heC, a, A, m, δ, z, hδ, hat, hwait, hδτ, haτ, hslab, hz, hzc, hmem⟩

end Bamler.MetricFlow.Correspondence

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

/-- Positive actual curvature-radius liminf gives completed-II smoothness at an
original kernel-convergent strict-past point, in the canonical supported family. -/
theorem isSmoothAt_of_original_kernelConvergence_curvatureRadius_liminf_pos
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (xInf : Pinf.flow.SpaceTime)
    (hiInf : Pinf.times.OrdConnected)
    (hleftInf : ∀ t ∈ Pinf.times, ∃ s ∈ Pinf.times, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest Pinf.times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ Pinf.times → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier)
    (pInf : Pinf.flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T)
    (hradius : 0 < liminf (fun k => curvatureRadius (S k) (x k) (t k)) atTop) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    let top : ∀ o, IsGreatest (P o).times T :=
      fun o => match o with | none => hTInf | some k => hT k
    let pole : ∀ o, (full o).Slice ⟨T, (top o).1⟩ :=
      fun o => match o with | none => pInf | some k => p k
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full Pinf.times,
      ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times) (fun _ => subset_rfl)
        (fullConjugate fun o => (full o).conjugateHeatKernelOfGreatest (top o) (pole o)) ∅ →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∃ C' : Correspondence.{u, v} (fun o => (P o).flow) Pinf.times,
        HEq C' (C.restrictSourceSupport μ) ∧
        ∃ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
          (hcompat : RegularPartsCompatible P), IsSmoothAt C' ∅ hI hIn hcompat xInf := by
  intro F μ sources domains P full top pole y C hconv hy
  have hHF (k : ℕ) : (F k).IsHConcentrated (bamlerHn n) := by
    simpa only [finrank_euclideanSpace_fin] using
      isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
  have hsupport (k : ℕ) (s : (D k).carrier) (hs : (s : ℝ) < T) :
      (Measure.support (((F k).conjugateHeatKernelOfGreatest (hT k) (p k) |>.probability s) :
        Measure ((F k).Slice s))) = univ := by
    rw [ConjugateHeatFlow.support_eq_sliceSupport (F k) (μ k) s ⟨T, (hT k).1⟩ hs]
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ (hi k) _ _ _
      (t := ⟨T, (hT k).1⟩) hs
  obtain ⟨C', heC, a, A, m, δ, z, hδ, hat, hwait, hδτ, haτ, hslab,
      hz, hzc, hmem⟩ := originalLocalizedSupportData Pinf xInf hiInf hleftInf hHInf F μ hi
    hTInf hT hτ₀ hanchor hincl pInf p t x ht hsupport C hconv hy
  have hI : ∀ o, (P o).times.OrdConnected := by
    intro o
    cases o with
    | none => exact hiInf
    | some k => exact hi k
  have hIn : ∀ o, (P o).times.Nontrivial := by
    intro o
    cases o with
    | none =>
      obtain ⟨s, hs, hst⟩ := hleftInf T hTInf.1
      exact ⟨s, hs, T, hTInf.1, hst.ne⟩
    | some k =>
      obtain ⟨s, hs, hst⟩ := hleft k T (hT k).1
      exact ⟨s, hs, T, (hT k).1, hst.ne⟩
  have hH : ∀ o, (P o).flow.IsHConcentrated (bamlerHn n) := by
    intro o
    cases o with
    | none => exact hHInf
    | some k => exact (hHF k).restrictSupport (μ k)
  have hcompat : RegularPartsCompatible P := compatibilityOfConcentration P hH
  let zs : ∀ k, (sources k).flow.SpaceTime := fun k => ⟨t k, z k⟩
  have hzc' : C'.PointConvergesWithin (fun o => (extend (P := P) xInf zs o).time)
      (fun o => (extend (P := P) xInf zs o).point) ∅ := hzc
  have hmem' : ∀ᶠ k in atTop, ∃ hb : T - m ∈ (D k).carrier,
      (⟨(zs k).time, (zs k).point.val⟩ : (F k).SpaceTime) ∈
        (F k).parabolicNeighborhood ⟨⟨T, (hT k).1⟩, p k⟩ A m 0 hb := by
    filter_upwards [hmem, hz] with k hk heq
    obtain ⟨hb, hk⟩ := hk
    refine ⟨hb, ?_⟩
    change (⟨t k, (z k).val⟩ : (F k).SpaceTime) ∈ _
    rw [heq]
    exact hk
  have hrad : 0 < liminf (fun k => curvatureRadius (S k) (zs k).point.val (zs k).time) atTop := by
    have he : (fun k => curvatureRadius (S k) (zs k).point.val (zs k).time) =ᶠ[atTop]
        (fun k => curvatureRadius (S k) (x k) (t k)) := hz.mono fun k hk => by
      change curvatureRadius (S k) (z k).val (t k) = _
      rw [hk]
    rw [Filter.liminf_congr he]
    exact hradius
  have hbelow : ¬ IsGreatest Iinf (xInf.time : ℝ) := by
    intro h
    exact (not_le_of_gt ht) (h.2 (Pinf.subset hTInf.1))
  refine ⟨C', heC, hI, hIn, hcompat, ?_⟩
  exact isSmoothAt_of_original_parabolicNeighborhood_curvatureRadius_liminf_pos
    Pinf xInf S hi hreg hleft hf hK A m δ hδ hT hslab hwait hδτ haτ p hN
    hbelow hat ht C' hI hIn hcompat zs hzc' hmem' hrad
end RicciFlow.Bamler.Structure
