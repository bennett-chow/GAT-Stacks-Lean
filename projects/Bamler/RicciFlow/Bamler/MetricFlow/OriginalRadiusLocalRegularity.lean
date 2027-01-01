/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusLipschitz

/-!
# Local regularity of the selected radius in actual spacetime neighborhoods

The continuous pullback of the same radius through an actual convergence chart inherits
the original-source local regularity. At finite positive centers it has a Lipschitz real
representative in genuine coordinates, with an open spacetime image. At infinite centers
it is constant infinite on an actual open spacetime neighborhood. The coordinate dimension
is the selected chart dimension; no equality with the original physical dimension is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w

private theorem isOpen_inverse_chart_image
    {X : Type v} [TopologicalSpace X] {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (p : M)
    (V : Set (X × EuclideanSpace ℝ (Fin d))) (hV : IsOpen V)
    (hsub : V ⊆ univ ×ˢ (extChartAt (𝓡 d) p).target) :
    IsOpen ((fun z : X × EuclideanSpace ℝ (Fin d) =>
      (z.1, (extChartAt (𝓡 d) p).symm z.2)) '' V) := by
  let χ := extChartAt (𝓡 d) p
  let f : X × M → X × EuclideanSpace ℝ (Fin d) := fun z => (z.1, χ z.2)
  have hf : ContinuousOn f (univ ×ˢ χ.source) :=
    continuous_fst.continuousOn.prodMk ((continuousOn_extChartAt p).comp
      continuous_snd.continuousOn (fun _ hz => hz.2))
  have heq : (fun z : X × EuclideanSpace ℝ (Fin d) => (z.1, χ.symm z.2)) '' V =
      (univ ×ˢ χ.source) ∩ f ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt := (hsub hy).2
      refine ⟨⟨mem_univ _, χ.map_target hyt⟩, ?_⟩
      change (y.1, χ (χ.symm y.2)) ∈ V
      rwa [χ.right_inv hyt]
    · rintro ⟨hz, hVf⟩
      refine ⟨f z, hVf, ?_⟩
      change (z.1, χ.symm (χ z.2)) = z
      rw [χ.left_inv hz.2]
  rw [heq]
  exact hf.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_source p)) hV

namespace Bamler.MetricFlow

private theorem isOpenEmbedding_strictPast_chart
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (T : ℝ) :
    IsOpenEmbedding (fun z : ↥(interior φ.times ∩ Iio T) × φ.Carrier =>
      φ.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)) := by
  have hsub : interior φ.times ∩ Iio T ⊆ φ.times := fun _ ht => interior_subset ht.1
  have hopen : IsOpen (((↑) : φ.times → ℝ) ⁻¹' (interior φ.times ∩ Iio T)) :=
    (isOpen_interior.inter isOpen_Iio).preimage continuous_subtype_val
  exact φ.isOpenEmbedding_toSpaceTime.comp
    ((IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion hsub hopen)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding)

private theorem strictPast_chart_mem
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) {T : ℝ}
    (z : ↥(interior φ.times ∩ Iio T) × φ.Carrier) :
    φ.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩) ∈
      F.regularPart ∩ {x | (x.time : ℝ) < T} :=
  ⟨φ.isRegularPoint _
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp z.1.2.1)), z.1.2.2⟩

end Bamler.MetricFlow

namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence

/-- At every positive covered strict-past center the selected original radius has actual
local regularity: a finite positive Lipschitz coordinate neighborhood or a genuinely open
spacetime neighborhood on which the same radius is infinite. -/
theorem original_radius_local_regularity_of_chart_limits
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      {ι : Type w} (Q : ι → ConvergenceChart P C J) (N : ι → ℕ)
      (hadm : ∀ a k, N a ≤ k → interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes),
        let F : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
            (Q a).lim.Carrier) → ℝ≥0∞ :=
          fun a k z => if hk : N a ≤ k then
            curvatureRadius (S k)
              (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                ((Q a).toCarrier k z.2)).val z.1
            else 0
        ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
          (∀ a z, Tendsto (fun k => F a k z) atTop
            (𝓝 (R ((Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩))))) →
          ∀ U : Set Pinf.flow.SpaceTime,
            ContinuousOn R {z | (z.time : ℝ) < T} →
            (∀ z ∈ U, (z.time : ℝ) < T →
              ∃ a : ι, ∃ p : (Q a).lim.Carrier, ∃ t : (Q a).lim.times,
                (t : ℝ) ∈ interior (Q a).lim.times ∧
                  (Q a).lim.toSpaceTime (p, t) = z) →
            ∀ x ∈ U, (x.time : ℝ) < T → 0 < R x →
              ∃ a : ι, ∃ p : (Q a).lim.Carrier,
                ∃ t₀ : ↥(interior (Q a).lim.times ∩ Iio T),
                  (Q a).lim.toSpaceTime (p, ⟨t₀, interior_subset t₀.2.1⟩) = x ∧
                  (t₀ : ℝ) = (x.time : ℝ) ∧ x ∈ Pinf.flow.regularPart ∧
                  (R x = ⊤ → ∃ V : Set Pinf.flow.SpaceTime,
                    IsOpen V ∧ x ∈ V ∧
                      V ⊆ Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ∧
                      ∀ z ∈ V, R z = ⊤) ∧
                  (R x ≠ ⊤ →
                    let χ := extChartAt (𝓡 (Q a).lim.dim) p
                    let Ψ : (↥(interior (Q a).lim.times ∩ Iio T) ×
                        EuclideanSpace ℝ (Fin (Q a).lim.dim)) → Pinf.flow.SpaceTime :=
                      fun z => (Q a).lim.toSpaceTime
                        (χ.symm z.2, ⟨z.1, interior_subset z.1.2.1⟩)
                    ∃ L : ℝ≥0, ∃ V : Set (↥(interior (Q a).lim.times ∩ Iio T) ×
                        EuclideanSpace ℝ (Fin (Q a).lim.dim)),
                      IsOpen V ∧ (t₀, χ p) ∈ V ∧ V ⊆ univ ×ˢ χ.target ∧
                        IsOpen (Ψ '' V) ∧ x ∈ Ψ '' V ∧
                        Ψ '' V ⊆ Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ∧
                        (∀ z ∈ V, χ.symm z.2 ∈ χ.source ∧
                          ((Ψ z).time : ℝ) = (z.1 : ℝ) ∧
                          0 < R (Ψ z) ∧ R (Ψ z) ≠ ⊤) ∧
                        LipschitzOnWith L (fun z => (R (Ψ z)).toReal) V) := by
  intro sources domains P A J C ι Q N hadm F R hlim U hR hcover x hx hxT hxpos
  obtain ⟨a, p, t, ht, hpt⟩ := hcover x hx hxT
  have htime : (t : ℝ) = (x.time : ℝ) :=
    congrArg (fun z : Pinf.flow.SpaceTime => (z.time : ℝ)) hpt
  let t₀ : ↥(interior (Q a).lim.times ∩ Iio T) := ⟨t, ht, htime ▸ hxT⟩
  let e : (↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier) →
      Pinf.flow.SpaceTime :=
    fun z => (Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
  have he : IsOpenEmbedding e := MetricFlow.isOpenEmbedding_strictPast_chart (Q a).lim T
  have heMem (z) : e z ∈ Pinf.flow.regularPart ∩ {q | (q.time : ℝ) < T} :=
    MetricFlow.strictPast_chart_mem (Q a).lim z
  have hbase : e (t₀, p) = x := hpt
  let g : C(↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier, ℝ≥0∞) :=
    ⟨R ∘ e, hR.comp_continuous he.continuous (fun z => (heMem z).2)⟩
  have hregular := original_convergence_chart_radius_limit_locallyLipschitz S hi hleft hreg
    hf hK hT pole Pinf C (Q a) (N a) (hadm a) g (hlim a) t₀ p
  have hgbase : g (t₀, p) = R x := congrArg R hbase
  refine ⟨a, p, t₀, hbase, htime, hbase ▸ (heMem (t₀, p)).1, ?_, ?_⟩
  · intro htop
    have hnear : {z | g z = ⊤} ∈ 𝓝 (t₀, p) := hregular.1 (hgbase.trans htop)
    let V := interior {z | g z = ⊤}
    have hV : IsOpen V := isOpen_interior
    have hcenter : (t₀, p) ∈ V := mem_interior_iff_mem_nhds.mpr hnear
    refine ⟨e '' V, he.isOpenMap V hV, hbase ▸ mem_image_of_mem e hcenter, ?_, ?_⟩
    · rintro z ⟨y, _hy, rfl⟩
      exact heMem y
    · rintro z ⟨y, hy, rfl⟩
      exact interior_subset (s := {z | g z = ⊤}) hy
  · intro hfinite χ Ψ
    obtain ⟨L, V₀, hV₀, htarget, hval, hLip⟩ :=
      hregular.2 (hgbase.symm ▸ hxpos) (hgbase.symm ▸ hfinite)
    let V := interior V₀
    have hV : IsOpen V := isOpen_interior
    have hcenter : (t₀, χ p) ∈ V := mem_interior_iff_mem_nhds.mpr hV₀
    have hsub : V ⊆ univ ×ˢ χ.target := interior_subset.trans htarget
    have hΨ : Ψ '' V = e '' ((fun z : ↥(interior (Q a).lim.times ∩ Iio T) ×
        EuclideanSpace ℝ (Fin (Q a).lim.dim) => (z.1, χ.symm z.2)) '' V) :=
      image_comp e (fun z : ↥(interior (Q a).lim.times ∩ Iio T) ×
        EuclideanSpace ℝ (Fin (Q a).lim.dim) => (z.1, χ.symm z.2)) V
    have hopen : IsOpen (Ψ '' V) := by
      rw [hΨ]
      exact he.isOpenMap _ (isOpen_inverse_chart_image p V hV hsub)
    have hΨbase : Ψ (t₀, χ p) = x := by
      change e (t₀, χ.symm (χ p)) = x
      rw [χ.left_inv (mem_extChartAt_source p)]
      exact hbase
    refine ⟨L, V, hV, hcenter, hsub, hopen,
      hΨbase ▸ mem_image_of_mem Ψ hcenter, ?_, ?_, hLip.mono interior_subset⟩
    · rintro z ⟨y, _hy, rfl⟩
      exact heMem (y.1, χ.symm y.2)
    · intro z hz
      exact ⟨χ.map_target (hsub hz).2, rfl, hval z (interior_subset hz)⟩

end Bamler.SmoothFlow
