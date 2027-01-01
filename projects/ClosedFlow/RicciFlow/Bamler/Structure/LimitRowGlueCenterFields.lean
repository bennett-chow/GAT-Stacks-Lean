/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConstruct

/-! # The structure fields from consistent chartwise centres: the children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4.

`LimitRowGlueCenterFieldsStatement E` (`LimitRowGlueCenterConstruct.lean`) is proved in
`LimitRowGlueCenterFieldsAssembly.lean` from the six children stated here. They concern one
reparametrization family `Θ^α_k : X^∞ → X^∞` read in every chart as the chartwise centre
`Θ^{α,c,c'}_k` (`LrgcfChartIdentity`):

* `LimitRowGlueCenterFieldsPiecesStatement` (countable compact pieces of `ℛ*` inside members);
* `LimitRowGlueCenterFieldsReparamStatement` (a family `Θ^α_k` with the chart identity);
* `LimitRowGlueCenterFieldsSliceStatement` (the slice fields of `Θ^α_k`);
* `LimitRowGlueCenterFieldsInjStatement` (`Θ^α_k` is injective on compacta, same times);
* `LimitRowGlueCenterFieldsEquicontStatement` (the atlas maps are equicontinuous, same times);
* `LimitRowGlueCenterFieldsSmoothStatement` (the glued maps are smooth on compacta).

The predicates `LrgcfThetaGood`, `LrgcfChartIdentity` and `LrgcfLocal` are statement shapes,
not hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Predicates

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **Good chartwise centre families** (the three hypotheses of
`LimitRowGlueCenterFieldsStatement`): eventually smooth on compacta of the chart regions over
`W_α`, `C^∞`-convergent to `Prod.snd` there, and pairwise agreeing in `M_k`
(`LrgccCentresAgree`). A predicate, not a hypothesis. -/
def LrgcfThetaGood (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)) : Prop :=
  (∀ (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
    ∀ K ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact K →
      ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (Θ α c c' hc' k) q) ∧
  (∀ (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (A.dom α)) (Θ α c c' hc')
      Prod.snd) ∧
  (∀ (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
    ∀ (α₂ : A.ι) (c₂ : R.flow.RegularChart)
      (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim)))
      (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier),
      LrgccCentresAgree A α c c' (Θ α c c' hc') α₂ c₂ c₂' (Θ α₂ c₂ c₂' hc₂'))

/-- **The chart identity of a reparametrization family.** On every compact set `Q` of chart
coordinates over `W_α`, for large `k`, `Θ^α_k(c(c'⁻¹ z, σ)) = c(c'⁻¹ Θ^{α,c,c'}_k(σ, z), σ)`
for `(σ, z) ∈ Q`. A predicate, not a hypothesis. -/
def LrgcfChartIdentity (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim))
    (rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier),
    ∀ Q ⊆ lrstChartRegion₀ c c' (A.dom α), IsCompact Q →
      ∀ᶠ k in atTop, ∀ q ∈ Q, ∀ h : q.1 ∈ c.times,
        rp α k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) =
          c.toSpaceTime (c'.symm (Θ α c c' hc' k q), ⟨q.1, h⟩)

/-- **Local confinement of a reparametrization family.** Near every `x ∈ W_α`, for large `k`,
`Θ^α_k` maps a neighbourhood of `x` into a compact subset of `W_α ∩ N`, for any prescribed
neighbourhood `N` of `x`. A predicate, not a hypothesis. -/
def LrgcfLocal (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime) : Prop :=
  ∀ α, ∀ x ∈ A.dom α, ∀ N ∈ 𝓝 x, ∃ U ∈ 𝓝 x, ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
    K' ⊆ A.dom α ∧ K' ⊆ N ∧ ∀ᶠ k in atTop, ∀ y ∈ U, rp α k y ∈ K'

end Predicates

/-! ## The children -/

variable (E) in
/-- **Child (countable compact pieces).** In the situation of the core, over a local atlas with
a member, there are compact sets `L_n ⊆ W_{α_n}` (`n ∈ ℕ`) such that every compact `K ⊆ ℛ*`
lies in finitely many of them, `K ⊆ ⋃_{n < N} L_n`, and meets each in a compact set.

*Why true.* `ℛ*` is open, Hausdorff (`ℛ* ⊆ ℛ`, `limitRowStar_subset_regularPart`, `ℛ` is
Hausdorff), weakly locally compact and σ-compact (`limitRowStarTopology`), hence locally compact
and Lindelöf. Each `x ∈ ℛ*` lies in some open `W_α` and has a compact neighbourhood `L ⊆ W_α`;
countably many interiors cover `ℛ*`. A compact `K ⊆ ℛ*` is covered by finitely many interiors,
and `K ∩ L_n` is compact since compact sets of the Hausdorff `ℛ*` are closed there. Estimated
100-200 lines. -/
def LimitRowGlueCenterFieldsPiecesStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ, Nonempty A.ι →
        ∃ (αn : ℕ → A.ι) (L : ℕ → Set R.flow.SpaceTime), (∀ n, IsCompact (L n)) ∧
          (∀ n, L n ⊆ A.dom (αn n)) ∧
          ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
            (∃ N : ℕ, K ⊆ ⋃ (n : ℕ) (_ : n < N), L n) ∧ ∀ n, IsCompact (K ∩ L n)

variable (E) in
/-- **Child (the reparametrization family).** In the situation of the core, good chartwise
centre families `Θ` give a time-preserving family `Θ^α_k` satisfying the chart identity
(`LrgcfChartIdentity`) in every chart.

*Why true.* Choose countably many charts `(c_n, c_n')` with compact sets `M_n` of space-time
inside the images of `interior c_n.times × c_n'.target`, whose interiors cover `ℛ*` (as in the
pieces child), and for `x ∈ W_α` with `n` least with `x ∈ M_n` set
`Θ^α_k x = c_n(c_n'⁻¹ Θ^{α,c_n,c_n'}_k(σ, c_n' x), σ)` (`x` elsewhere). For a compact `Q` of
chart coordinates over `W_α` in a chart `(c, c')`, only finitely many `n` occur, and for each
the agreement of the `(α, c_n, c_n')` and `(α, c, c')` centres on the compact set of matched
pairs gives `ψ^α_k(Θ^α_k x) = ψ^α_k(c(c'⁻¹ Θ^{α,c,c'}_k(σ, z), σ))`; both points lie, for
large `k`, in a fixed compact subset of `W_α` at the same time (`Θ → Prod.snd` uniformly), so
`A.eventually_injOn` gives the identity. Estimated 300-400 lines. -/
def LimitRowGlueCenterFieldsReparamStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgcfThetaGood A Θ →
        ∃ rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
          (∀ α k x, ((rp α k x).time : ℝ) = x.time) ∧ LrgcfChartIdentity A Θ rp

variable (E) in
/-- **Child (the slice fields).** In the situation of the core, a time-preserving family
`Θ^α_k` with the chart identity and local confinement, for good chartwise centres, has the slice
fields `reparam_slice_smooth` and `reparam_slice` of `LimitRowGlueCenterData`.

*Why true.* At a time `s` interior to `c.times` the slice read of `Θ^α_k` is, for large `k` on
compacta, the slice `w ↦ Θ^{α,c,c'}_k(s, w)` (chart identity), smooth and `C^∞`-convergent to
the identity as a slice of a joint `C^∞` convergence. At an endpoint `s` of `c.times` (still
`s < 0`), every point of the slice lies in a regular chart `c₁` with `s` interior
(`ℛ* ⊆ ℛ`, `R.times = Iic 0`); the slice transition `χ` of `c` and `c₁` at time `s` is a
smooth local diffeomorphism (`RegularChart.exists_sliceTransition_isometry`), and the slice read
is `χ⁻¹ ∘ Θ^{α,c₁,c₁'}_k(s, ·) ∘ χ` near the point, which converges by the chain rule; finitely
many such charts cover a compact set. Estimated 300-400 lines. -/
def LimitRowGlueCenterFieldsSliceStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgcfThetaGood A Θ →
        ∀ rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
        (∀ α k x, ((rp α k x).time : ℝ) = x.time) → LrgcfChartIdentity A Θ rp →
        LrgcfLocal A rp →
        (∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
          ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
          ∀ Q : Set (EuclideanSpace ℝ (Fin c.dim)), IsCompact Q → Q ⊆ c'.target →
            (∀ z ∈ Q, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α) →
            ∀ᶠ k in atTop, ∀ z ∈ Q,
              ContDiffAt ℝ ∞ (fun w => lrgcRead (rp α k) c c' (s, w)) z) ∧
        ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
          ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
          MapCInfConvergenceOnCompacts
            {z | z ∈ c'.target ∧ c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α}
            (fun k w => lrgcRead (rp α k) c c' (s, w)) (fun w => w)

variable (E) in
/-- **Child (injectivity of the reparametrizations).** In the situation of the core, a
time-preserving family `Θ^α_k` with the chart identity and local confinement, for good
chartwise centres, is injective on same-time pairs of a compact `K ⊆ W_α` for large `k`.

*Why true.* Near the diagonal: every `x ∈ K` has a convex chart ball `B` over `W_α` on whose
slices `Θ^{α,c,c'}_k(σ, ·)` is `C¹`-close to the identity for large `k` (`‖D Θ - id‖ < 1/2`),
hence injective, and `Θ^α_k = c ∘ Θ^{α,c,c'}_k ∘ c⁻¹` there (chart identity). Away from the
diagonal: the compact set of same-time pairs of `K` outside the union of the `B × B` consists
of pairs `x ≠ y`, separated by disjoint neighbourhoods (`ℛ*` is Hausdorff), which `Θ^α_k`
preserves for large `k` (local confinement). Estimated 200-300 lines. -/
def LimitRowGlueCenterFieldsInjStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgcfThetaGood A Θ →
        ∀ rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
        (∀ α k x, ((rp α k x).time : ℝ) = x.time) → LrgcfChartIdentity A Θ rp →
        LrgcfLocal A rp →
        ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
          ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → rp α k x = rp α k y →
            x = y

variable (E) in
/-- **Child (equicontinuity of the local maps).** In the situation of the core, over a local
atlas, every `x ∈ W_α` has a neighbourhood on which, for large `k`, same-time points have
`ψ^α_k`-images `g_k(T_k + t)`-closer than a prescribed `ε`.

*Why true.* Take a regular chart `(c, c')` at `x` with `t(x)` interior (`ℛ* ⊆ ℛ`,
`R.times = Iic 0`) and a convex chart ball `B` over `W_α` around `x`. The joint metric field
`A.joint_metric` (order `0`) bounds the pulled-back metrics `(ψ^α_k)^* g_k(T_k + σ)` on `B`
uniformly for large `k`, and the slices of `ψ^α_k` are smooth there (`A.eventually_slice_smooth`),
so the image of a coordinate segment in a slice has `g_k(T_k + σ)`-length at most a constant
times its coordinate length; `riemannianEDistOf` is at most that length. Estimated 200-350
lines. -/
def LimitRowGlueCenterFieldsEquicontStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ α, ∀ x ∈ A.dom α, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U, ∀ z ∈ U,
          (y.time : ℝ) = z.time →
          riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + y.time)) (A.map α k y)
              (A.map α k z) < ENNReal.ofReal ε

variable (E) in
/-- **Child (smoothness of the glued maps).** In the situation of the core, for good chartwise
centres, a time-preserving family `Θ^α_k` with the chart identity and local confinement, and
maps `ψ_k` with `ψ_k = ψ^α_k ∘ Θ^α_k` on compacta of `W_α` for large `k` (`Θ^α_k` landing in a
fixed compact subset of `W_α`), the maps `ψ_k` have the fields `eventually_slice_smooth` and
`eventually_joint_smooth` of `LimitRowGlueCenterData`.

*Why true.* Both fields are smoothness within sets on which `ψ_k = ψ^α_k ∘ Θ^α_k`. Cover the
compact set by finitely many chart balls `(c₁, c₁')` at interior times over `W_α`; there
`Θ^α_k = c₁ ∘ (σ, Θ^{α,c₁,c₁'}_k) ∘ c₁⁻¹` (chart identity), smooth for large `k`. Read through
any regular chart `c`, the transition `c₁⁻¹ ∘ c` is smooth: on a slice at any time of `c.times`
by `RegularChart.exists_sliceTransition_isometry`, and jointly at interior times by the
compatibility of the regular charts of the `H`-concentrated `R.flow`
(`IsHConcentrated.transitionsTimeIndependent`,
`compatible_toRegularPartChart_of_transitionsTimeIndependent`, with
`(hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated`). The composite with the smooth reads of
`ψ^α_k` on the compact target (`A.eventually_slice_smooth`, `A.eventually_joint_smooth`) is
smooth within the set, uniformly over the charts `c`. Estimated 300-400 lines. -/
def LimitRowGlueCenterFieldsSmoothStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ,
        ∀ Θ : A.ι → ∀ (c : R.flow.RegularChart)
            (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
            ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
        LrgcfThetaGood A Θ →
        ∀ rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime,
        (∀ α k x, ((rp α k x).time : ℝ) = x.time) → LrgcfChartIdentity A Θ rp →
        LrgcfLocal A rp →
        ∀ map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M,
        (∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
            rp α k x ∈ K' ∧ map k x = A.map α k (rp α k x)) →
        (∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
          ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
            ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
              {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}) ∧
        ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
          ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
            ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
              ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
                (lrstRead (map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)

end RicciFlow.Bamler.Structure
