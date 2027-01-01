/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness

/-! # Actual local metric extensions under open spatial restriction -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem bilinear_restrictOpen_contMDiffAt
    (U : TopologicalSpace.Opens M)
    (l : (z : ℝ × M) → TangentSpace I z.2 →L[ℝ] TangentSpace I z.2 →L[ℝ] ℝ)
    (p : ℝ × U)
    (hl : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, l z⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (p.1, (p.2 : M))) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × U => (⟨z.2, l (z.1, (z.2 : M))⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : U => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) p := by
  let Φ : ℝ × U → ℝ × M := fun z => (z.1, (z.2 : M))
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Φ :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  let e := trivializationAt E (TangentSpace I : U → Type _) p.2
  have he : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p.2
  have hv (v : E) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun z : ℝ × U => (⟨z.2, e.symmL ℝ z.2 v⟩ : TangentBundle I U)) p :=
    ((e.contMDiffOn_symmL_section v).contMDiffAt (e.open_baseSet.mem_nhds he)).comp p
      contMDiffAt_snd
  have htan : ContMDiff I.tangent I.tangent ∞
      (tangentMap I I (Subtype.val : U → M)) :=
    (contMDiff_subtype_val (I := I) (U := U)).contMDiff_tangentMap (le_refl _)
  have hvm (v : E) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun z : ℝ × U => (⟨(z.2 : M), e.symmL ℝ z.2 v⟩ : TangentBundle I M)) p := by
    simpa only [Function.comp_def, tangentMap, mfderiv_subtype_val_apply] using
      htan.contMDiffAt.comp p (hv v)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  apply contMDiffAt_clm_of_pointwise
  intro w
  have happ := ContMDiffAt.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := fun z : ℝ × U => (z.2 : M))
    (ψ := fun z : ℝ × U => l (Φ z)) (hl.comp p hΦ.contMDiffAt) (hvm v) (hvm w)
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × U => l (Φ z) (e.symmL ℝ z.2 v) (e.symmL ℝ z.2 w)) p := by
    rw [contMDiffAt_totalSpace] at happ
    exact happ.2
  apply hs.congr_of_eventuallyEq
  have hbase : ∀ᶠ z : ℝ × U in 𝓝 p, z.2 ∈ e.baseSet :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  filter_upwards [hbase] with z hz
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := U)) (E₂ := TangentSpace I (M := U))
    (E₃ := Bundle.Trivial U ℝ) (x₀ := p.2) (x := z.2)
    (ϕ := l (Φ z)) (v := v) (w := w) hz hz (mem_univ _)]
  rw [(trivializationAt ℝ (Bundle.Trivial U ℝ) p.2).coe_linearMapAt_of_mem (mem_univ _)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hz v,
    ← Trivialization.symmL_apply (R := ℝ) _ hz w]
  rfl

/-- Restrict the original local coefficient witnesses to an open spatial subset,
retaining the entire original time set and the original metric. -/
theorem LocallySmoothOn.restrictOpen_timeSet
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (U : TopologicalSpace.Opens M) :
    LocallySmoothOn (fun t => (g t).restrictOpen U) J := by
  let Φ : ℝ × U → ℝ × M := fun z => (z.1, (z.2 : M))
  have hΦ : Continuous Φ := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  intro p hp
  obtain ⟨V, hV, l, hl, heq⟩ := hg (Φ p) ⟨hp.1, mem_univ _⟩
  obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hV
  refine ⟨Φ ⁻¹' W, hΦ.continuousAt.preimage_mem_nhds (hWo.mem_nhds hpW),
    fun z => l (Φ z), ?_, ?_⟩
  · intro z hz
    exact (bilinear_restrictOpen_contMDiffAt U l z
      (hl.contMDiffAt (mem_of_superset (hWo.mem_nhds hz) hWV))).contMDiffWithinAt
  · intro z hz hzs
    exact heq (Φ z) (hWV hz) ⟨hzs.1, mem_univ _⟩
end RicciFlow.Geometry.Metric.Family
