/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelectedOriginalRadiusNullity
import RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover
import RicciFlow.Bamler.Structure.TerminalNeighborhoodNullity
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas

/-! # Nullity for the radius on the original selected limit

The local estimates keep the atlas centers on their original terminal cylinder.
Only the measured set is restricted to a smaller closed time band. A countable
exhaustion gives a common exceptional set for all later conjugate kernels.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

private theorem fullFrame_windowDistance
    {I J : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    {G : ∀ o, MetricFlow.{u} (J o)} {A W B : Set ℝ}
    (hI : I = J) (hF : HEq F G)
    (C : Correspondence.{u, v} F A) (C' : Correspondence.{u, v} G A) (hC : HEq C C')
    (ν : ∀ o, (F o).ConjugateHeatFlow) (ν' : ∀ o, (G o).ConjugateHeatFlow)
    (hν : HEq ν ν') (k : ℕ) :
    (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin
        (some k) none (ν (some k)) (ν none) B =
      (C'.restrictTime (inter_subset_left : A ∩ W ⊆ A)).fDistanceWithin
        (some k) none (ν' (some k)) (ν' none) B := by
  cases hI
  cases eq_of_heq hF
  cases eq_of_heq hC
  cases eq_of_heq hν
  rfl

private theorem fullFrame_pointConvergence
    {I J : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    {G : ∀ o, MetricFlow.{u} (J o)} {A B : Set ℝ}
    (hI : I = J) (hF : HEq F G)
    (C : Correspondence.{u, v} F A) (C' : Correspondence.{u, v} G A) (hC : HEq C C')
    (T : ∀ o, I o) (T' : ∀ o, J o) (hT : HEq T T')
    (x : ∀ o, (F o).Slice (T o)) (x' : ∀ o, (G o).Slice (T' o)) (hx : HEq x x') :
    C.PointConvergesWithin T x B ↔ C'.PointConvergesWithin T' x' B := by
  cases hI
  cases eq_of_heq hF
  cases eq_of_heq hC
  cases eq_of_heq hT
  cases eq_of_heq hx
  rfl

/-- The Δ = 1 nullity conclusion for every already-realized original radius.
Only its convergence law on original source points is assumed. The covering
estimate is derived, and the limit, the correspondence and the radius stay fixed. -/
theorem original_radius_ae_nullity_of_original_point_convergence
    {n : ℕ} [NeZero n] :
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∀ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        (∀ z : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime,
          (z.time : ℝ) < T →
          ∀ (t : ∀ k, (D k).carrier) (x : ∀ k, M k),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 (R z))) →
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
          ∀ t : Pinf.times, (t : ℝ) < T → (t : ℝ) ∈ G →
            (Pinf.conjugate.probability t : Measure (Pinf.flow.Slice t))
              {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} = 0 ∧
            Pinf.flow.IsMeasureZeroSubset t
              {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} := by
  classical
  intro M _ _ _ _ _ _ Iinf FInf νInf hiInf hleftInf hHInf D S hi hreg hf
    K hK T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full
    C hdist R hR Pinf
  let full₀ : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
    | none => Pinf.flow
    | some k => F k
  have hdomains : (fun o => (P o).times) = domains := by
    funext o
    cases o <;> rfl
  have hfull : HEq full full₀ := by
    apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl
  have hCtype : Correspondence.{u, v} full Pinf.times =
      Correspondence.{u, v} full₀ Pinf.times := by
    congr 1
  let Cfull : Correspondence.{u, v} full₀ Pinf.times := cast hCtype C
  have hCfull : HEq C Cfull := (cast_heq hCtype C).symm
  let νfull : ∀ o, (full o).ConjugateHeatFlow := fun o => match o with
    | none => Pinf.conjugate
    | some k => μ k
  let νfull₀ : ∀ o, (full₀ o).ConjugateHeatFlow := fun o => match o with
    | none => Pinf.conjugate
    | some k => μ k
  have hνfull : HEq νfull νfull₀ := by
    apply Function.hfunext
    · rfl
    · intro o o' hoo
      cases hoo
      cases o <;> rfl
  have hνeq : Pinf.conjugate = Pinf.flow.conjugateHeatKernelOfGreatest hTInf pInf := by
    obtain ⟨ht, hs⟩ := hpoint
    let : Subsingleton (Pinf.flow.Slice ⟨T, hTInf.1⟩) := hs
    apply ConjugateHeatFlow.ext
    intro t
    apply Subtype.ext
    exact (Pinf.conjugate.probability_eq_kernel_of_subsingleton ⟨T, hTInf.1⟩
      pInf t (hTInf.2 t.2)).trans
      (Pinf.flow.conjugateHeatKernelOfGreatest_probability hTInf pInf t).symm
  have hν : ∀ t, ((Pinf.flow.conjugateHeatKernelOfGreatest hTInf pInf).probability t :
      Measure (Pinf.flow.Slice t)).support = univ := by
    rw [← hνeq]
    exact Pinf.fullSupport
  have hconvFull : ∀ a b : ℝ, Icc a b ⊆ Pinf.times →
      (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
      Tendsto (fun i => (Cfull.restrictTime
        (inter_subset_left : Pinf.times ∩ Icc a b ⊆ Pinf.times)).fDistanceWithin
        (some i) none (μ i)
          (Pinf.flow.conjugateHeatKernelOfGreatest hTInf pInf) ∅) atTop (𝓝 0) := by
    intro a b hab
    refine ⟨hincl a b hab, ?_⟩
    rw [← hνeq]
    exact (hdist a b hab).congr' (Eventually.of_forall fun k =>
      fullFrame_windowDistance (W := Icc a b) (B := ∅) hdomains hfull
        C Cfull hCfull νfull νfull₀ hνfull k)
  obtain ⟨CS, _heCS, _htCS, hpair, _hproject⟩ :=
    exists_restrictSourceSupport_pairConvergence.{u, v} Pinf F μ C
  have hconvSupport : MetricFlowPair.ConvergesWithinOnCompacts P CS ∅ := by
    apply hpair ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simp only [empty_inter]
      exact hdist a b hab
  obtain ⟨r₀, C₀, hcov⟩ :=
    CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover.{u, v}
      (canonicalSplittingRegularity_one.{u} n)
  have hR₀ : ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
      ∀ (t : ∀ k, (D k).carrier) (x : ∀ k, M k),
        Cfull.PointConvergesWithin
          (fun o => match o with | none => z.time | some k => t k)
          (fun o => match o with | none => z.point | some k => x k) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 (R z)) := by
    intro z hzt t x hx
    apply hR z hzt t x
    let θ : ∀ o, (P o).times := fun o => match o with
      | none => z.time
      | some k => t k
    let θ₀ : ∀ o, domains o := fun o => match o with
      | none => z.time
      | some k => t k
    let xs : ∀ o, (full o).Slice (θ o) := fun o => match o with
      | none => z.point
      | some k => x k
    let xs₀ : ∀ o, (full₀ o).Slice (θ₀ o) := fun o => match o with
      | none => z.point
      | some k => x k
    apply (fullFrame_pointConvergence hdomains hfull C Cfull hCfull θ θ₀ ?_ xs xs₀ ?_).mpr hx
    all_goals
      apply Function.hfunext
      · rfl
      · intro o o' hoo
        cases hoo
        cases o <;> rfl
  have hcover : ∀ (A Tm : ℝ≥0) (η : Ioi (0 : ℝ)),
      T - (Tm : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times →
      ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
          let V : Set Pinf.flow.SpaceTime :=
            {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
              Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase
          ∃ c : Finset Pinf.flow.SpaceTime, (c : Set _) ⊆ V ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + 1 - (η : ℝ)) ∧
            ∀ z ∈ V, ∃ q ∈ c,
              ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
    intro A Tm η hpast
    let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
      ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), η)
    refine ⟨r₀ q, C₀ q, (hcov q).1.1, le_trans zero_le_one (hcov q).2.1.le, ?_⟩
    intro r hr hbase
    have hk : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 2 - (1 : ℕ) := by push_cast; ring
    have he : -((n + 1 : ℕ) : ℝ) - (η : ℝ) = -(n : ℝ) - 2 + 1 - (η : ℝ) := by
      push_cast
      ring
    simpa only [q, he] using (hcov q).2.2 M D S hi hreg hf K hK T hT p hanchor hN
      Pinf.times Pinf.flow hTInf pInf hiInf hHInf hν Cfull hconvFull R hR₀ hpast r hr
      (n + 1) hk hbase
  obtain ⟨G, hG, hGc, hzero⟩ :=
    radius_zero_ae_measureZeroSubset_of_original_source_covers S hi hreg hf hK hT hτ₀
      hanchor p hN Pinf CS hconvSupport hiInf hiInf hleftInf hHInf hTInf pInf R hcover
  refine ⟨G, hG, hGc, ?_⟩
  intro t htT htG
  have hz := hzero t htT htG
  exact ⟨(Pinf.conjugate.measure_eq_zero_iff_isMeasureZeroSubset
    (s := ⟨T, hTInf.1⟩) htT _).mpr hz, hz⟩

end RicciFlow.Bamler.Structure
