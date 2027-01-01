/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCutoffParameter
import RicciFlow.Geometry.Manifold.CompactSupportCover
import RicciFlow.Analysis.Calculus.MapConvergence.EventualSum

/-! # Global smooth physical representatives of marked compact tests -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal BigOperators
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v w
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- Every smooth compactly supported Euclidean test with support covered by
marked chart interiors has *one global smooth physical representative per stage*.
The representatives converge to the same test in every fixed smooth
parametrization of every regular convergence chart at the marked time. -/
theorem exists_physical_marked_test
    (hS : Setting (B.subsequencePairs ρ) C J H) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (ht : t ∈ (ofConjugateHeatFlowSupport μ).times)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, t ∈ interior (K i).lim.times)
    (θ : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩ → Euc 4) (hinj : Function.Injective θ)
    (hloc : ∀ i, IsLocalDiffeomorph (𝓡 (K i).lim.dim) (𝓡 4) ∞
      (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩))
    (f : Euc 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hcov : tsupport f ⊆ ⋃ i, range (θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩)) :
    ∃ G : ℕ → S.Space → ℝ, (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (G n)) ∧
      ∀ (L : ConvergenceChart (B.subsequencePairs ρ) C J) (hL : t ∈ interior L.lim.times)
        (V : Set (Euc 4)) (_ : IsOpen V) (P : Euc 4 → L.lim.Carrier),
        ContMDiffOn (𝓡 4) (𝓡 L.lim.dim) ∞ P V →
        MapCInfConvergenceOnCompacts V (fun n => G n ∘ B.chartPointAt L n (r n) ∘ P)
          (f ∘ θ ∘ L.lim.slice ⟨t, interior_subset hL⟩ ∘ P) := by
  classical
  let π (i : ι) := θ ∘ (K i).lim.slice ⟨t, interior_subset (hK i)⟩
  have hemb (i : ι) : IsOpenEmbedding (π i) :=
    (hloc i).isLocalHomeomorph.isOpenEmbedding_of_injective
      (hinj.comp ((K i).lim.injective_slice _))
  obtain ⟨n₀, i, g, hg, hsum⟩ := RicciFlow.Geometry.Manifold.exists_finite_smooth_decomposition
    (fun i => range (π i)) (fun i => (hemb i).isOpen_range) f hf hfc hcov
  let a (j : Fin n₀) := g j ∘ π (i j)
  have hac (j : Fin n₀) : ContMDiff (𝓡 (K (i j)).lim.dim) 𝓘(ℝ) ∞ (a j) :=
    (hg j).1.contMDiff.comp (hloc (i j)).contMDiff
  have has (j : Fin n₀) : HasCompactSupport (a j) := by
    let D := tsupport (g j)
    have hD : IsCompact D := (hg j).2.1
    have hpre : IsCompact (π (i j) ⁻¹' D) := by
      apply (hemb (i j)).isEmbedding.isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (hg j).2.2]
    apply hpre.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ _)
    · exact fun x hx => subset_tsupport _ hx
    · exact (isClosed_tsupport _).preimage (hemb _).continuous
  have hlm (j : Fin n₀) (z : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, ht⟩) :
      B.chartPushforwardLimit (K (i j)) (interior_subset (hK (i j))) (a j) z = g j (θ z) := by
    let k := (K (i j)).lim.slice ⟨t, interior_subset (hK (i j))⟩
    by_cases hz : z ∈ range k
    · obtain ⟨p, rfl⟩ := hz
      exact B.chartPushforwardLimit_slice (K (i j)) _ _ p
    have hnot : θ z ∉ tsupport (g j) := by
      intro h
      obtain ⟨p, hp⟩ := (hg j).2.2 h
      exact hz ⟨p, hinj hp⟩
    change (range k).indicator _ z = _
    exact (indicator_of_notMem hz _).trans (image_eq_zero_of_notMem_tsupport hnot).symm
  let G (j : Fin n₀) (n : ℕ) := B.chartPushforwardAt (K (i j)) n (r n) (a j)
  have hGc (j : Fin n₀) : ∀ᶠ n in atTop, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (G j n) :=
    (B.eventually_chartPushforwardAt_smooth (K (i j)) hr (hK (i j)) (a j) (hac j) (has j)).mono
      fun _ hn => hn.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr hGc)
  let G₀ (n : ℕ) : S.Space → ℝ := if N ≤ n then fun y => ∑ j, G j n y else 0
  refine ⟨G₀, fun n => ?_, ?_⟩
  · by_cases hn : N ≤ n
    · simp only [G₀, ite_eq_left hn]
      exact contMDiff_finsetSum fun j _ => hN n hn j
    · simp only [G₀, ite_eq_right hn]
      exact contMDiff_const
  intro L hL V hV P hP
  let Q := θ ∘ L.lim.slice ⟨t, interior_subset hL⟩ ∘ P
  let χ (n : ℕ) := B.chartPointAt L n (r n) ∘ P
  have hlim (j : Fin n₀) :
      MapCInfConvergenceOnCompacts V (fun n => G j n ∘ χ n) (g j ∘ Q) ∧
        ContDiffOn ℝ ∞ (g j ∘ Q) V := by
    have h := B.mapCInf_chartPushforward_in_parameter (K (i j)) L hS hr (hK (i j)) hL
      (a j) (hac j) (has j) hV P hP
    have he : B.chartPushforwardLimit (K (i j)) (interior_subset (hK (i j))) (a j) =
        g j ∘ θ := funext (hlm j)
    simpa only [he, G, χ, Q, Function.comp_def] using h
  have hstage (j : Fin n₀) : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G j n ∘ χ n) V := by
    by_cases hne : Nonempty L.lim.Carrier
    · filter_upwards [B.eventually_chartPointAt_pullMetric L hL hr hne.some, hGc j] with n hπ hgc
      exact contMDiffOn_iff_contDiffOn.mp
        (hgc.comp_contMDiffOn (hπ.2.choose.contMDiff.comp_contMDiffOn hP))
    · exact (hne ⟨P 0⟩).elim
  have hsum' := RicciFlow.Analysis.mapCInf_sum_eventually hV (fun j => (hlim j).1)
    (fun j => (hlim j).2) hstage
  apply hsum'.congr_eventually hV
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact fun x _ => by simp only [G₀, ite_eq_left hn]; rfl
  · exact fun x _ => (hsum (Q x)).symm

end BryantBlueprint.PhysicalSourceSlabs
