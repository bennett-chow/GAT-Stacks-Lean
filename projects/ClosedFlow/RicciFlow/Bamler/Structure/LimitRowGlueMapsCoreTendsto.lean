/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRegularConvergenceProof
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly

/-! # The gluing core with point convergence, over a local atlas and the gluing

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`limitRowGlueMapsCoreTendsto_of_children` proves the frozen
`LimitRowGlueMapsCoreTendstoStatement E` from two named children:

* `LimitRowGlueLocalAtlasTendstoStatement E` (**local maps with point convergence**, new):
  along a further subsequence `σ ∘ ns` of every subsequence `σ`, a local atlas `A`
  (`LimitRowGlueLocalAtlas`) such that, for `x ∈ W_α` and slab times `sₖ → t(x)` in
  `[shiftStart, 0)`, every sequence `yₖ` which is `g_k(T_k + t(x))`-close to `ψ^α_k x` gives row
  points `(yₖ, sₖ)` converging to `x` within `C`;
* `LimitRowGlueLocalGluedStatement E` (**centre-of-mass gluing**, existing): over every local
  atlas there is a glued map `C⁰`-close to each local map on compacta of `W_α`.

**Proved here.** The glued map over the atlas of the first child is globalized by
`limitRowGlueEventual_of_glued` (which keeps the maps), and the core is cut out of the eventual
maps by the threshold diagonal of `limitRowGlueMapsCore_of_children`, again keeping the maps
(`LimitRowGlueEventual.exists_core`). For `x ∈ ℛ*` pick `α` with `x ∈ W_α`; the `near` field of
the glued map on `{x}` is the closeness hypothesis of the first child, so the glued points
converge.

*Why the first child is true.* The local maps are those of `LimitRowGlueLocalAtlasStatement`:
`ψ^α_k(φ_∞(p, t)) = φ_k(toCarrier_k p, t)` for the chart `K_α` of `thm921_atlas_of_setting`
(Bamler II Theorem 9.21). By the metric convergence and injectivity of `ψ^α_k` near `x`
(invariance of domain), a point `yₖ` with `d_{g_k(T_k + t(x))}(yₖ, ψ^α_k x) → 0` is `ψ^α_k x''ₖ`
with `x''ₖ → x` in the slice `ℛ*_{t(x)}`; by `ψ^α_k^* ∂_t → ∂_t` uniformly near `x`, the row point
`(yₖ, sₖ)` is `ψ^α_k x'ₖ` with `x'ₖ → x` in `ℛ*`; Theorem 9.21(c) (points of the chart image
converge within `C` to their limit) gives the convergence within `C`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (local maps with point convergence, Bamler II Theorem 9.21(c) and 9.31(c)).** In
the situation of the core, along a further subsequence `σ ∘ ns` of every subsequence `σ` there
is a local atlas `A` of maps into the rows such that for `x ∈ W_α`, slab times
`sₖ → t(x)` with `sₖ ∈ [shiftStart, 0)`, and points `yₖ` of the rows with
`d_{g_k(T_k + t(x))}(yₖ, ψ^α_k x) → 0`, the row points `(yₖ, sₖ)` converge to `x` within `C`.
See the module docstring for why it is true. -/
def LimitRowGlueLocalAtlasTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns),
          ∀ α, ∀ x ∈ A.dom α, ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 (x.time : ℝ)) →
            (∀ k, s k ∈ Ico (Z (φ ((σ ∘ ns) k))).shiftStart 0) →
            ∀ y : ∀ k, (Z (φ ((σ ∘ ns) k))).M,
            (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
              riemannianEDistOf (I := 𝓘(ℝ, E))
                ((Z (φ ((σ ∘ ns) k))).S.base.metric ((Z (φ ((σ ∘ ns) k))).T + x.time))
                (y k) (A.map α k x) < ENNReal.ofReal ε) →
            LimitRowPointsConvergeWithin C (σ ∘ ns) s y x

/-- The child gives the local maps of `LimitRowGlueLocalAtlasStatement`. -/
theorem limitRowGlueLocalAtlas_of_tendsto
    (h : LimitRowGlueLocalAtlasTendstoStatement.{u} E) :
    LimitRowGlueLocalAtlasStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, A, -⟩ := h Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, ⟨A⟩⟩

/-! ## The core keeping the maps -/

/-- **The core cut out of given eventual glued maps, keeping the maps**: the threshold diagonal
of `limitRowGlueMapsCore_of_children`, for one given `G`. -/
theorem LimitRowGlueEventual.exists_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hZ.2.1 κ) :
    ∃ Gc : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ, Gc.map = G.map := by
  obtain ⟨hwl, hsc⟩ := limitRowStarTopology Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨V, hVo, hVm, hVc, hVex⟩ :=
    exists_open_exhaustion_of_isOpen (isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat)
  choose Kc hKc hVK hKS using hVc
  have hN : ∀ m, ∃ N, ∀ k ≥ N, G.Good (V m) k := fun m =>
    (eventually_atTop.1 (G.eventually_good (hKc m) (hKS m))).imp fun _ hN k hk =>
      (hN k hk).mono (hVK m)
  choose N hN using hN
  set N' : ℕ → ℕ := fun m => (Finset.range m).sup N with hN'def
  set W : ℕ → Set R.flow.SpaceTime := fun m => if m = 0 then ∅ else V (m - 1) with hWdef
  have hWgood : ∀ m k, N' m ≤ k → G.Good (W m) k := by
    intro m k hk
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact G.good_empty k
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hN j k ((Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self j))).trans hk)
  have hWm : Monotone W := by
    intro m n h
    rcases m with _ | i
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · rcases n with _ | j
      · omega
      · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact hVm (by omega)
  have hWo : ∀ m, IsOpen (W m) := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact isOpen_empty
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hVo j
  have hWS : ∀ m, W m ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hVK j).trans (hKS j)
  set mk : ℕ → ℕ := fun k => Nat.findGreatest (fun m => N' m ≤ k) k with hmkdef
  have hmk : ∀ k, N' (mk k) ≤ k := fun k =>
    Nat.findGreatest_spec (P := fun m => N' m ≤ k) (Nat.zero_le k) (by simp [hN'def])
  have hmkm : Monotone mk := fun k l h => Nat.findGreatest_mono (fun _ hm => hm.trans h) h
  refine ⟨
    { domain := fun k => W (mk k)
      map := G.map
      domain_open := fun k => hWo (mk k)
      domain_mono := fun k l h => hWm (hmkm h)
      domain_subset := fun k => hWS (mk k)
      exhausts := fun K hK hKS' => ?_
      injOn := fun k => (hWgood (mk k) k (hmk k)).1
      slice_smooth := fun c k s hs => (hWgood (mk k) k (hmk k)).2.1 c s hs
      slice_metric := G.slice_metric
      joint_smooth := fun c k c' hc' => (hWgood (mk k) k (hmk k)).2.2 c c' hc'
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      density_joint := G.density_joint
      kernel_pairs := G.kernel_pairs }, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hVex K hK hKS'
  refine eventually_atTop.2 ⟨max (m₀ + 1) (N' (m₀ + 1)), fun k hk => ?_⟩
  have h1 : m₀ + 1 ≤ mk k :=
    Nat.le_findGreatest (P := fun m => N' m ≤ k) (le_of_max_le_left hk) (le_of_max_le_right hk)
  refine hm₀.trans (le_trans ?_ (hWm h1))
  simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  exact subset_rfl

/-! ## The target -/

/-- **The gluing core with point convergence over its two children** (local maps with point
convergence; centre-of-mass gluing). -/
theorem limitRowGlueMapsCoreTendsto_of_children
    (hloc : LimitRowGlueLocalAtlasTendstoStatement.{u} E)
    (hglued : LimitRowGlueLocalGluedStatement.{u} E) :
    LimitRowGlueMapsCoreTendstoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, A, hA⟩ := hloc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨Gl⟩ := hglued Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ (hσ.comp hns) A
  obtain ⟨Gc, hGc⟩ := LimitRowGlueEventual.exists_core hlim hZ hlt hS
    (limitRowGlueEventual_of_glued hZ.2.1 hS hI hIn hcompat A Gl)
  have hmap : Gc.map = Gl.map := hGc
  refine ⟨ns, hns, Gc, fun x hx s hs hsI => ?_⟩
  obtain ⟨α, hα⟩ := mem_iUnion.1 (A.cover hx)
  refine hA α x hα s hs hsI _ fun ε hε => ?_
  filter_upwards [Gl.near α {x} isCompact_singleton (singleton_subset_iff.2 hα) ε hε] with k hk
  rw [hmap]
  exact hk x rfl

end RicciFlow.Bamler.Structure
