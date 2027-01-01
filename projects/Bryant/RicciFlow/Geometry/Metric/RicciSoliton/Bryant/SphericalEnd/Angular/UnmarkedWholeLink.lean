/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedRoundPatch
import DifferentialGeometry.Topology.Manifold.StereographicChart

/-! # Synchronizing the axial direction across an entire compact link

The two stereographic parametrizations may use different angular coordinates.
Their common angular basepoint gives a single physical axial segment. Evaluating
the two subsequential height limits on that segment fixes one common sign.
-/
open Set Filter Metric Manifold Function
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Manifold
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {A E : Type*}

/-- The physical time-directional derivative at a fixed angular point. -/
def slabAxisDerivative (F : A × ℝ → ℝ) (z : A × ℝ) : ℝ :=
  deriv (fun t => F (z.1, t)) z.2

/-- Tests on all angular parameters belonging to a fixed compact covering set. -/
def SignedSlabConvergence (F : ℕ → A × ℝ → ℝ) (e : E → A) (K : Set E) (t : ℝ) : Prop :=
  let slab := K ×ˢ Icc (-1 : ℝ) 1
  TendstoUniformlyOn (fun n z => F n (e z.1, z.2)) (fun z => t * z.2) atTop slab ∧
  TendstoUniformlyOn (fun n z => slabAxisDerivative (F n) (e z.1, z.2)) (fun _ => t) atTop slab

/-- Passing to any further subsequence preserves both local marked-height tests. -/
theorem SignedSlabConvergence.subseq {F : ℕ → A × ℝ → ℝ} {e : E → A} {K : Set E}
    {t : ℝ} (h : SignedSlabConvergence F e K t) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    SignedSlabConvergence (F ∘ σ) e K t :=
  ⟨h.1.seq_tendstoUniformlyOn σ hs.tendsto_atTop, h.2.seq_tendstoUniformlyOn σ hs.tendsto_atTop⟩

private theorem cover_uniform {F : ℕ → A × ℝ → ℝ} {l : ℝ → ℝ}
    {a b : E → A} {K L : Set E} (hcover : ∀ q, q ∈ a '' K ∨ q ∈ b '' L)
    (ha : TendstoUniformlyOn (fun n z => F n (a z.1, z.2)) (fun z => l z.2) atTop
      (K ×ˢ Icc (-1 : ℝ) 1))
    (hb : TendstoUniformlyOn (fun n z => F n (b z.1, z.2)) (fun z => l z.2) atTop
      (L ×ˢ Icc (-1 : ℝ) 1)) :
    TendstoUniformlyOn F (fun z => l z.2) atTop (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [ha ε hε, hb ε hε] with n h₁ h₂ z hz
  rcases hcover z.1 with ⟨v, hv, hv'⟩ | ⟨v, hv, hv'⟩
  · simpa only [hv'] using h₁ (v, z.2) ⟨hv, hz.2⟩
  · simpa only [hv'] using h₂ (v, z.2) ⟨hv, hz.2⟩

/-- One orientation on the entire marked slab from two angular charts. On
each chart the local compactness theorem can choose a subsequence and sign
independently. No compatibility of the potential limits is assumed. -/
theorem exists_global_signed_slab {F : ℕ → A × ℝ → ℝ} {a b : E → A} {K L : Set E}
    {x y : E} (hx : x ∈ K) (hy : y ∈ L) (hcommon : a x = b y)
    (hcover : ∀ q, q ∈ a '' K ∨ q ∈ b '' L)
    (ha : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      SignedSlabConvergence (F ∘ σ) a K t)
    (hb : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ t, (t = 1 ∨ t = -1) ∧ SignedSlabConvergence (F ∘ σ ∘ τ) b L t) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      SignedSlabConvergence (F ∘ σ) id univ t := by
  obtain ⟨σ, hσ, t, ht, h₁⟩ := ha
  obtain ⟨τ, hτ, t', _, h₂⟩ := hb σ hσ
  have h₁' := h₁.subseq τ hτ
  have hA := h₁'.1.tendsto_at (x := (x, 1)) ⟨hx, by norm_num⟩
  have hB := h₂.1.tendsto_at (x := (y, 1)) ⟨hy, by norm_num⟩
  simp only [comp_apply, hcommon, mul_one] at hA hB
  obtain rfl := tendsto_nhds_unique hA hB
  refine ⟨σ ∘ τ, hσ.comp hτ, t, ht, ?_⟩
  exact ⟨cover_uniform (l := fun z => t * z) hcover h₁'.1 h₂.1,
    cover_uniform (l := fun _ => t) hcover h₁'.2 h₂.2⟩

end BryantBlueprint.SphericalEnd
