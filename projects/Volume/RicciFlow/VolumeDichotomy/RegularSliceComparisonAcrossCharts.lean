/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularChartMetricTransport
import RicciFlow.Bamler.Spacetime.SliceTransition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict

/-! # Transport of a physical compact-mass comparison to a prescribed chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On an overlap, transport a supplied comparison using the fixed slice
transition. Its subsequence is unchanged and every new embedding factors
through the original embedding by a single map independent of the row. -/
theorem RegularSliceComparison.exists_on_chart_overlap
    (φ ψ : F.RegularChart) {t : ℝ} (ht : t ∈ φ.times) (hs : t ∈ ψ.times)
    {x : φ.Carrier} {y : ψ.Carrier} (hxy : φ.toSpaceTime (x, ⟨t, ht⟩) = ψ.toSpaceTime (y, ⟨t, hs⟩))
    (μ : Measure (F.Slice ⟨t, φ.times_subset ht⟩)) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (ν : ℕ → Measure N) (c : RegularSliceComparison (ψ.metric t) y G ν
      (fun B => μ.real (ψ.slice ⟨t, hs⟩ '' B))) :
    ∃ c' : RegularSliceComparison (φ.metric t) x G ν (fun B => μ.real (φ.slice ⟨t, ht⟩ '' B)),
      c'.seq = c.seq ∧ ∃ e : c'.domain → c.domain, (∀ i, c'.embed i = c.embed i ∘ e) ∧
        ∀ z, φ.slice ⟨t, ht⟩ z.val = ψ.slice ⟨t, hs⟩ (e z).val := by
  obtain ⟨_, χ, B, hB, hx, hxy', hslice, hχ, hmet⟩ :=
    RegularChart.exists_sliceTransition_isometry φ ψ ht hs hxy
  have hcont : ContinuousOn χ B := fun z hz =>
    (hχ ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  let U : Opens φ.Carrier := ⟨B ∩ χ ⁻¹' (c.domain : Set ψ.Carrier),
    hcont.isOpen_inter_preimage hB c.domain.isOpen⟩
  have hxU : x ∈ U := ⟨hx, show χ x ∈ c.domain from hxy'.symm ▸ c.contains⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
  let f (z : U) := χ z.val
  have hf : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 ψ.dim) ∞ f :=
    isLocalDiffeomorph_restrict_open U fun z => hχ ⟨z.val, z.property.1⟩
  let e (z : U) : c.domain := ⟨f z, z.property.2⟩
  have he : IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 ψ.dim) ∞ e :=
    fun z => isLocalDiffeomorphAt_subtypeCodRestrict (fun a : U => a.property.2) (hf z)
  have eqSlice (z : U) : φ.slice ⟨t, ht⟩ z.val = ψ.slice ⟨t, hs⟩ (e z).val :=
    eq_of_heq (SpaceTime.mk.inj (hslice z.val z.property.1)).2
  have einj : Injective e := by
    intro z w h
    apply Subtype.ext
    apply φ.injective_slice ⟨t, ht⟩
    rw [eqSlice, eqSlice, h]
  have metric : localPullMetric ((ψ.metric t).restrictOpen c.domain) e he =
      (φ.metric t).restrictOpen U := by
    rw [← localPullMetric_subtype_val (ψ.metric t) c.domain,
      localPullMetric_comp (ψ.metric t) (Subtype.val : c.domain → ψ.Carrier) e
        (isLocalDiffeomorph_subtype_val c.domain) he hf]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    have hd : mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) f z =
        (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ z.val).comp
          (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) (Subtype.val : U → φ.Carrier) z) :=
      mfderiv_comp _ ((hχ ⟨z.val, z.property.1⟩).mdifferentiableAt (by decide))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    change (localPullMetric (ψ.metric t) f hf).inner z v w = _
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, hd]
    simpa only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply] using
      hmet z.val z.property.1 v w
  let emb i := c.embed i ∘ e
  have hd i : IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ (emb i) :=
    isLocalDiffeomorph_comp (c.localDiffeo i) he
  refine ⟨⟨U, hxU, c.seq, c.strict, emb, hd, fun i => (c.injective i).comp einj, ?_, ?_⟩,
    rfl, e, fun _ => rfl, eqSlice⟩
  · have hc := regularSlice_metric_convergence_precomp e he einj _ _ c.metric
    simpa only [metric, localPullMetric_comp _ _ _ _ _ (hd _)] using hc
  · intro C hC
    have hm := c.compactMass (e '' C) (hC.image he.contMDiff.continuous)
    have same : ψ.slice ⟨t, hs⟩ '' (Subtype.val '' (e '' C)) =
        φ.slice ⟨t, ht⟩ '' (Subtype.val '' C) := by
      simp only [image_image]
      exact image_congr fun z _ => (eqSlice z).symm
    rw [same] at hm
    simpa only [emb, image_image, Function.comp_def] using hm

end RicciFlow.VolumeDichotomy
