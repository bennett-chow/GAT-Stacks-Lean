/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceReparamProof
import RicciFlow.Analysis.Manifold.LocalReadConvergence

/-! # The preimage-limit step, split at the paper's steps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (the points
`(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815; `Lem_nu_Pstar_bound`, l.5816), with Bamler II,
Theorem 9.31. `CodimTwoSliceWindowPreimageLimitStatementGen` (`CodimTwoSliceReparamProof.lean`)
is proved (`codimTwoSliceWindowPreimageLimit_of_localLimit`) over one strictly smaller child,
with a generic step proved in `Analysis/Manifold/LocalReadConvergence.lean`:

* `CodimTwoSliceWindowPreimageLocalLimitStatementGen` (Arzelà–Ascoli, Bamler-specific): after a
  subsequence the preimages `θ_{ψ j}` converge through regular-chart reads to a map
  `ι : N → ℛ*_{-a}` with isometric regular-chart patches (`LocalReadConvergence`);
* `LocalReadReparamStatement` (generic, proved: `localReadReparam`): for an injective limit the
  maps `h_j = ι⁻¹ ∘ θ_{ψ j}` are near-identity reparametrizations.

The injectivity of `ι` is proved here: if `ι x = ι x'` with `x ≠ x'`, the `θ_{ψ j}` take the
value `ι x` near `x` and near `x'` (`LocalReadConvergence.eventually_exists_eq`, the
quantitative inverse function theorem), so `L'.chart_{ψ j} = D.map_{ψ j} ∘ θ_{ψ j}` takes one
value at two points of `L'.domain_{ψ j}` in disjoint neighbourhoods, against `L'.chart_injOn`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the preimages converge through regular-chart reads; Arzelà–Ascoli and Bamler II
Theorem 9.31(a)).** In the situation of `CodimTwoSliceWindowPreimageLimitStatementGen`, after a
subsequence `ψ` there is `ι : N → ℛ*_{-a}` with isometric regular-chart patches at `-a` such
that `θ_{ψ j} → ι` through local reads (`LocalReadConvergence`): near each `x`, for a regular
chart `c` of `R` around `ι x` (`-a` interior to its times, `c.dim = n` by `D.dim_eq`) and an
atlas chart `c'` of `c.Carrier` (read through `ℝⁿ ≅ ℝ^{c.dim}`), with `e = c(c'⁻¹(·), -a)`,
`ι = e ∘ θ` and eventually `θ_{ψ j} = e ∘ θ_j` on a neighbourhood `W` of `x`, `θ` is smooth with
bijective differential (an isometry `g → g'_{-a}` between equal dimensions) and `θ_j → θ` in
`C^∞`.

Why true. On each compact `K` the `θ_j` take values in a fixed compact `K' ⊆ ℛ*_{-a}` and
`L'.chart_j = D.map_j ∘ θ_j` there; `D.map_j` is injective on `D.domain j` (`D.injOn`), smooth
(`D.slice_smooth`) and almost isometric on compacta of `ℛ*_{-a}` (`D.slice_metric`), hence by
the inverse function theorem an open embedding near `K'` with images of balls containing balls of
a uniform radius, so `θ_j = (D.map_j|)⁻¹ ∘ L'.chart_j` is smooth near `K` and equicontinuous.
Read in regular charts, `θ_j` is an isometry from `L'.chart_j^* g_j(T_j - a)` to
`D.map_j^* g_j(T_j - a)`, both converging in `C^∞` (`L'.metric_converges`, `D.slice_metric`), so
all its chart derivatives are bounded (the isometry bootstrap, `isometryDerivBounds`).
Arzelà–Ascoli over an exhaustion of `N` (σ-compact) and a diagonal subsequence give the limit
`θ`, an isometry `g → g'_{-a}`; `ι x` is a cluster point of `θ_j x ∈ K'`, so lies in
`K' ⊆ ℛ*`.

Strictly smaller than `CodimTwoSliceWindowPreimageLimitStatementGen`: no injectivity and no
reparametrizations `h_j`. -/
def CodimTwoSliceWindowPreimageLocalLimitStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∀ θ : ℕ → N → R.flow.SpaceTime, (∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ι : N → R.flow.SpaceTime,
          (∀ x, ι x ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
          (∀ x, IsRegularSliceIsometricPatch g R (-a) ι x) ∧
          LocalReadConvergence n (fun j => θ (ψ j)) ι

/-- **The preimage-limit step** over the local limit (Arzelà–Ascoli) and the generic
reparametrization child; the injectivity of the limit is proved here from `L'.chart_injOn`. -/
theorem codimTwoSliceWindowPreimageLimit_of_children {n : ℕ}
    (hA : CodimTwoSliceWindowPreimageLocalLimitStatementGen.{u} E n)
    (hC : LocalReadReparamStatement.{u, u}) :
    CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa θ hθ
  obtain ⟨ψ, hψ, ι, hstar, hpatch, hloc⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa θ hθ
  have hinj : Function.Injective ι := by
    have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
    intro x x' hxx'
    by_contra hne
    obtain ⟨U, U', hU, hU', hxU, hxU', hUU'⟩ := t2_separation hne
    obtain ⟨K₁, hK₁, hK₁x⟩ := exists_compact_mem_nhds x
    obtain ⟨K₂, hK₂, hK₂x⟩ := exists_compact_mem_nhds x'
    obtain ⟨K₀, -, -, -, hev⟩ := hθ (K₁ ∪ K₂) (hK₁.union hK₂)
    have hev' := hψ.tendsto_atTop.eventually hev
    have hex := hψ.tendsto_atTop.eventually (L'.exhausts _ (hK₁.union hK₂))
    have h1 := hloc.eventually_exists_eq x (U ∩ K₁) (inter_mem (hU.mem_nhds hxU) hK₁x)
    have h2 := hloc.eventually_exists_eq x' (U' ∩ K₂) (inter_mem (hU'.mem_nhds hxU') hK₂x)
    obtain ⟨j, hj, hjx, ⟨b, hb, hbe⟩, ⟨b', hb', hbe'⟩⟩ :=
      (hev'.and (hex.and (h1.and h2))).exists
    have hch : L'.chart (ψ j) b = L'.chart (ψ j) b' := by
      rw [(hj b (Or.inl hb.2)).2.2, (hj b' (Or.inr hb'.2)).2.2, hbe, hbe', hxx']
    exact hUU'.ne_of_mem hb.1 hb'.1
      (L'.chart_injOn (ψ j) (hjx (Or.inl hb.2)) (hjx (Or.inr hb'.2)) hch)
  obtain ⟨h, h1, h2, h3, h4⟩ := hC N R.flow.SpaceTime (fun j => θ (ψ j)) ι hloc hinj
  exact ⟨ψ, hψ, ι, hinj, hstar, hpatch, h, h1, h2, h3, h4⟩

/-- **The preimage-limit step** over the local limit (Arzelà–Ascoli) alone. -/
theorem codimTwoSliceWindowPreimageLimit_of_localLimit {n : ℕ}
    (hA : CodimTwoSliceWindowPreimageLocalLimitStatementGen.{u} E n) :
    CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n :=
  codimTwoSliceWindowPreimageLimit_of_children hA localReadReparam

end RicciFlow.Bamler.Structure
