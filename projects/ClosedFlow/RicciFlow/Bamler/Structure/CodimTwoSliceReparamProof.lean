/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifyStrictProof
import RicciFlow.Analysis.Manifold.ReparamFunctionLimit

/-! # The slice reparametrization and the transfer of function limits

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (points `(x'_i, t'_i) → x'_∞`
within `𝒞`, l.5815; `Lem_nu_Pstar_bound`, l.5816); Bamler II, Theorem 9.31.

## The analytic transfer is false as stated

`ManifoldReparamFunctionLimitStatement` (`CodimTwoSliceGlueIdentifyStrictProof.lean`) takes
arbitrary functions `f_j`. `MapCInfConvergenceOnCompacts` is phrased with Mathlib's
`iteratedFDeriv`, whose junk value `0` at non-differentiable points does not commute with a
nonlinear change of variables. Counterexample (`d = 1`, `N = ℝ`, the identity chart, `q = id`):
`h_j z = z + t_j sin z` (`t_j → 0`); `W` a bounded continuous nowhere differentiable function;
`ψ_j` smooth with `ψ_j z = z` for `|z| < ρ_j → 0` and `|ψ_j| ≤ ρ_j`. Let `E_j` be the `C¹`
function with `E_j(0) = 0` and `E_j'(h_j z) h_j'(z) = ψ_j z + t_j z² W z - t_j cos z`, and put
`e_j = E_j + t_j 𝟙_{0}`, `f_j = q + e_j`, `G_j = f_j ∘ h_j`. Then `e_j` is discontinuous only at
`0`, `e_j'` is nowhere differentiable (it jumps at `0`), so every `iteratedFDeriv` of `e_j` is
`O(ρ_j + t_j)` on compacta and `f_j → q`. But `G_j - q = t_j sin + e_j ∘ h_j` has derivative
`ψ_j z + t_j z² W z` at `z ≠ 0` and (junk) `0 = ψ_j 0` at `0`, so its second derivative at `0`
is `1` for every `j`. The hypotheses on `h` hold, so the conclusion fails at `K = {0}`, `p = 2`.

The faithful sibling `ManifoldReparamFunctionLimitStatement'` adds that the `f_j` are smooth near
each compact set eventually (as the row functions read through smooth charts are); it is proved
(`manifoldReparamFunctionLimit'`). The same junk mechanism applies to the transfer clause of
`CodimTwoSliceWindowLimitEmbedStatementGen'`, whose `Q` is arbitrary; its sibling
`CodimTwoSliceWindowLimitEmbedStatementGen''` asks, in the transfer clause, that the compositions
`Q ∘ D.map ∘ ι` be smooth near each compact set eventually, and is proved over the
reparametrization child and the proved transfer (`codimTwoSliceWindowLimitEmbed_of_children''`).

## The reparametrization, split at the paper's steps

`CodimTwoSliceWindowReparamStatementGen` is proved over two strictly smaller children
(`codimTwoSliceWindowReparam_of_children`): the capture `CodimTwoSliceWindowCaptureStatementGen`
(chart points lie in `D.map` of a fixed compact set of `ℛ*_{-a}`) and the Arzelà–Ascoli step
`CodimTwoSliceWindowPreimageLimitStatementGen` (the preimages converge to an embedding).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The analytic transfer, with smooth functions -/

/-- **`ManifoldReparamFunctionLimitStatement` for functions smooth near compact sets.**
Identical to `ManifoldReparamFunctionLimitStatement` except for the hypothesis that the `f_j`
are smooth near each compact set eventually. Faithful: in Bamler II Theorem 9.31 and Bamler III
l.5781, 5803–5838 the transferred functions are smooth row functions read through smooth charts;
the unprimed form is false (module docstring). Why true: `mapCInfConvergenceOnCompacts_of_reparam`
(Faà di Bruno in each chart, `mapCPConvergenceOn_comp_of_eventually_contDiffOn`). -/
def ManifoldReparamFunctionLimitStatement' : Prop :=
  ∀ {d : ℕ} (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (f G : ℕ → N → ℝ) (h : ℕ → N → N) (q : N → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun j z => f j (c.symm z)) (fun z => q (c.symm z))) →
    (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f j) U) →
    (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ContMDiffOn (𝓡 d) (𝓡 d) ∞ (h j) U) →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K →
      ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source) →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N,
      MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id) →
    (∀ K : Set N, IsCompact K → ∀ᶠ j in atTop, ∀ x ∈ K, G j x = f j (h j x)) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun j z => G j (c.symm z)) (fun z => q (c.symm z))

/-- **The analytic transfer for smooth functions** (proved). -/
theorem manifoldReparamFunctionLimit' : ManifoldReparamFunctionLimitStatement'.{u} := by
  intro _ _ _ _ _ _ _ _ _ hq hf hfs hsm hsrc hconv hG _ hc
  exact RicciFlow.Analysis.Manifold.mapCInfConvergenceOnCompacts_of_reparam hq hf hfs hsm hsrc
    hconv hG hc

/-! ## The limit embedding with smooth transferred functions -/

variable (E) in
/-- **`CodimTwoSliceWindowLimitEmbedStatementGen'` with smooth transferred functions.** Identical
to `CodimTwoSliceWindowLimitEmbedStatementGen'` except that the transfer clause also asks that
the compositions `Q ∘ D.map ∘ ι` along `ψ ∘ χ` be smooth near each compact set eventually.
Faithful: the paper transfers limits of smooth row functions (the coordinates `y` and the
radial functions, smooth where they are read); the unprimed clause, with arbitrary `Q`, meets the
junk-derivative counterexample of the module docstring. Why true: the reparametrization child
and `manifoldReparamFunctionLimit'` (`codimTwoSliceWindowLimitEmbed_of_children''`). -/
def CodimTwoSliceWindowLimitEmbedStatementGen'' (n : ℕ) : Prop :=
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
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ι : N → R.flow.SpaceTime,
          Function.Injective ι ∧
          (∀ x, ι x ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
          (∀ x, IsRegularSliceIsometricPatch g R (-a) ι x) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ (fun x => D.map (ψ i) (ι x)) '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            StrictMono χ →
            (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ i in atTop,
              ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
                (fun x => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι x))) U) →
            (ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q ∧
              ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, MapCInfConvergenceOnCompacts c.target
                (fun i z => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι (c.symm z))))
                (fun z => q (c.symm z))) →
            L'.FunctionLimit Q (fun i => ψ (χ i)) q

/-- **The limit embedding with smooth transferred functions** over the reparametrization child,
with the proved analytic transfer. -/
theorem codimTwoSliceWindowLimitEmbed_of_children'' {n : ℕ}
    (hRe : CodimTwoSliceWindowReparamStatementGen.{u} E n) :
    CodimTwoSliceWindowLimitEmbedStatementGen''.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa
  obtain ⟨ψ, hψ, ι, hinj, hstar, hpatch, h, hcapH, hsm, hsrc, hconv⟩ :=
    hRe hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa
  refine ⟨ψ, hψ, ι, hinj, hstar, hpatch, fun K hK => ?_, ?_⟩
  · obtain ⟨K', hK', hev⟩ := hcapH K hK
    refine ⟨K', hK', hev.mono fun j hj => ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h j x, hj.1 hx, (hj.2 x hx).symm⟩
  · intro Q χ q hχ hQs hQ
    have hev : Tendsto χ atTop atTop := hχ.tendsto_atTop
    refine ⟨hQ.1, manifoldReparamFunctionLimit' N
      (fun i x => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι x)))
      (fun i x => Q (φ (κ (ψ (χ i)))) (L'.chart (ψ (χ i)) x)) (fun i => h (χ i)) q hQ.1
      hQ.2 hQs (fun K hK => ?_) (fun c hc K hKt hK => hev.eventually (hsrc c hc K hKt hK))
      (fun c hc => (hconv c hc).comp_subseq hχ) (fun K hK => ?_)⟩
    · obtain ⟨U, hU, hKU, hU'⟩ := hsm K hK
      exact ⟨U, hU, hKU, hev.eventually hU'⟩
    · obtain ⟨K', -, hK'⟩ := hcapH K hK
      refine (hev.eventually hK').mono fun i hi x hx => ?_
      rw [hi.2 x hx]

/-! ## The reparametrization, split at the paper's steps -/

variable (E) in
/-- **Child (the capture; Bamler III l.5815–5816, `Lem_nu_Pstar_bound`, with Bamler II
Theorem 9.31).** In the situation of `CodimTwoSliceWindowReparamStatementGen` (window time
`w < -a`), there are preimages `θ_j : N → ℛ*` such that on each compact `K ⊆ N`, eventually,
`θ_j x` lies in `D.domain j` and in a fixed compact subset of `ℛ*_{-a}` and
`L'.chart j x = D.map j (θ_j x)`.

Why true. Fix `K`. The density floor of `L'` (`density_lower`) and its curvature-radius floor
(`radius_lower`) give, by the local Harnack inequality at scale `r`, a floor `c' > 0` on the
`ν_i`-mass of the `r/4`-ball about `L'.chart_j x` at time `T_j - a` (this is the
`P*`-bound of `Lem_nu_Pstar_bound`, l.5816). The singular set is `ν^∞`-null, so a compact
`K₀ ⊆ ℛ*_{-a}` has `ν^∞(K₀) > 1 - c'/2`; by `density_tendsto`, `density_eq` and `slice_metric`
the `D.map_j`-image of `K₀` has `ν_j`-mass `> 1 - c'/2` eventually, so it meets each such ball.
Since `r_Rm` is `1`-Lipschitz and `D.map_j` are almost isometries near `K₀`, the chart point lies
in `D.map_j` of the compact set `K₁ = {y ∈ ℛ_{-a} : d(y, K₀) ≤ r/4, r_Rm(y) ≥ r/4} ⊆ ℛ*_{-a}`
(Theorem 9.31(c): the limit points have `r_Rm ≥ r`, so lie in `ℛ`). Put `θ_j x` the preimage
there (unique by `D.injOn`).

Strictly smaller than `CodimTwoSliceWindowReparamStatementGen`: no subsequence, no limit
embedding `ι`, no reparametrizations `h_j`. -/
def CodimTwoSliceWindowCaptureStatementGen (n : ℕ) : Prop :=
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
        ∃ θ : ℕ → N → R.flow.SpaceTime, ∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)

variable (E) in
/-- **Child (the preimages converge to an embedding; Arzelà–Ascoli and Bamler II Theorem
9.31(a)).** In the situation of `CodimTwoSliceWindowReparamStatementGen`, given preimages
`θ_j : N → ℛ*` of the chart points as in `CodimTwoSliceWindowCaptureStatementGen`, after a
subsequence `ψ` there are an injective `ι : N → ℛ*_{-a}` with isometric regular-chart patches
and maps `h_j : N → N` with `θ_{ψ j} = ι ∘ h_j` on each compact set eventually, `h_j` mapping
each compact set into a fixed compact set, smooth near each compact set eventually, and
`h_j → id` in `C^∞` in every chart.

Why true. On each compact `K` the `θ_j` take values in a fixed compact `K' ⊆ ℛ*_{-a}`, and in
regular charts of `ℛ_{-a}` they are `D.map_j|⁻¹ ∘ L'.chart_j`; since `L'.chart_j^* g_j → g` and
`D.map_j^* g_j → g^∞_{-a}` in `C^∞` (`metric_converges`, `slice_metric`), the `θ_j` are almost
isometries with all chart derivatives bounded. Arzelà–Ascoli over an exhaustion of `N` and a
diagonal subsequence give `θ_{ψ j} → ι` in `C^∞_loc` with `ι^* g^∞_{-a} = g`; `ι` is a local
diffeomorphism (equal dimensions, `D.dim_eq`), injective (an identification `ι x = ι x'` with
`x ≠ x'` would make the open maps `θ_j` and hence `L'.chart_j` non-injective on `L'.domain j`)
and open. Then `θ_{ψ j}(K) ⊆ ι(U)` eventually for an open `U ⊇ K` with compact closure, and
`h_j = ι⁻¹ ∘ θ_{ψ j}` there (`id` elsewhere) is smooth near `K`, maps `K` into `closure U`, and
`h_j → id` in `C^∞` since `θ_{ψ j} → ι` and `ι⁻¹` is smooth.

Strictly smaller than `CodimTwoSliceWindowReparamStatementGen`: the preimages of the chart points
are given, so the capture (the density-floor argument) is removed. -/
def CodimTwoSliceWindowPreimageLimitStatementGen (n : ℕ) : Prop :=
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
          Function.Injective ι ∧
          (∀ x, ι x ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
          (∀ x, IsRegularSliceIsometricPatch g R (-a) ι x) ∧
          ∃ h : ℕ → N → N,
            (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧ ∀ᶠ j in atTop,
              MapsTo (h j) K K' ∧ ∀ x ∈ K, θ (ψ j) x = ι (h j x)) ∧
            (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
              ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h j) U) ∧
            (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, ∀ K ⊆ c.target, IsCompact K →
              ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source) ∧
            ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
              MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id

/-- **The reparametrization** over the capture and the preimage-limit children. -/
theorem codimTwoSliceWindowReparam_of_children {n : ℕ}
    (hA : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hB : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n) :
    CodimTwoSliceWindowReparamStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa
  obtain ⟨θ, hθ⟩ := hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat
    κ hκ a ha N g L' D hwa
  obtain ⟨ψ, hψ, ι, hinj, hstar, hpatch, h, hcap, hsm, hsrc, hconv⟩ :=
    hB hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa θ hθ
  refine ⟨ψ, hψ, ι, hinj, hstar, hpatch, h, fun K hK => ?_, hsm, hsrc, hconv⟩
  obtain ⟨K', hK', hev⟩ := hcap K hK
  obtain ⟨K₀, _, _, _, hevθ⟩ := hθ K hK
  refine ⟨K', hK', ?_⟩
  filter_upwards [hev, hψ.tendsto_atTop.eventually hevθ] with j hj hj'
  exact ⟨hj.1, fun x hx => (hj' x hx).2.2.trans (congrArg _ (hj.2 x hx))⟩

/-- **The smooth-transfer limit embedding** over the capture and preimage-limit children. -/
theorem codimTwoSliceWindowLimitEmbed_of_reparam_children'' {n : ℕ}
    (hA : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hB : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n) :
    CodimTwoSliceWindowLimitEmbedStatementGen''.{u} E n :=
  codimTwoSliceWindowLimitEmbed_of_children'' (codimTwoSliceWindowReparam_of_children hA hB)

end RicciFlow.Bamler.Structure
