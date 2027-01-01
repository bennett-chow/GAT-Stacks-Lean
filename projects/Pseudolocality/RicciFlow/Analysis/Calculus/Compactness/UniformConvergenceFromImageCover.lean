/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Uniform convergence from relative image neighborhoods -/
noncomputable section
open Set Filter
open scoped Topology Uniformity
namespace RicciFlow.Analysis.Calculus.Compactness
variable {X V κ ι : Type*} {Y : κ → Type*}
  [TopologicalSpace X] [UniformSpace V] {l : Filter ι}

/-- Uniform convergence after coordinate pullback gives locally uniform
convergence on the original set when the coordinate images form relative
neighborhoods. Injectivity and disjointness are unnecessary. -/
theorem locallyUniform_of_image_neighborhood_cover
    (f : ι → X → V) (v : X → V) (S : Set X)
    (chart : ∀ i, Y i → X) (D : ∀ i, Set (Y i))
    (hcover : ∀ x ∈ S, ∃ i, chart i '' D i ∈ 𝓝[S] x)
    (hlim : ∀ i, TendstoUniformlyOn (fun n => f n ∘ chart i) (v ∘ chart i) l (D i)) :
    TendstoLocallyUniformlyOn f v l S := by
  intro U hU x hx
  obtain ⟨i, hi⟩ := hcover x hx
  refine ⟨chart i '' D i, hi, ?_⟩
  filter_upwards [hlim i U hU] with n hn
  rintro y ⟨z, hz, rfl⟩
  exact hn z hz

/-- The same convergence is uniform on each original compact subset; the
coordinate family and the selected sequence are unchanged. -/
theorem uniformOn_compact_of_image_neighborhood_cover
    (f : ι → X → V) (v : X → V) (S : Set X)
    (chart : ∀ i, Y i → X) (D : ∀ i, Set (Y i))
    (hcover : ∀ x ∈ S, ∃ i, chart i '' D i ∈ 𝓝[S] x)
    (hlim : ∀ i, TendstoUniformlyOn (fun n => f n ∘ chart i) (v ∘ chart i) l (D i))
    {Q : Set X} (hQ : IsCompact Q) (hQS : Q ⊆ S) :
    TendstoUniformlyOn f v l Q :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).mp
    ((locallyUniform_of_image_neighborhood_cover f v S chart D hcover hlim).mono hQS)

end RicciFlow.Analysis.Calculus.Compactness
