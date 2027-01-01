/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionChildren
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import RicciFlow.Bamler.Structure.SliceSplitIdentitiesProof
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge

/-! # Children of (S3′-a): the past slice action core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen (S3′-a) `PastSliceActionCoreStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`) is closed here by
`pastSliceActionCore'_of_children` over three children.

* (a-i) `PastSliceGradientCompleteStatement'`: with the binders of (S3′), on every slice manifold
  `SliceManifold R.flow t n`, `t < -1/2`, `n ≠ 0`, each gradient `∇(y∞ₐ ∘ val)` of the slice
  metric has a global integral curve through every point.
* (a-ii) `ParallelGradientRadialActionStatement` (generic): smooth functions `y₀, y₁` with
  orthonormal parallel gradients whose integral curves are complete generate an action `Φ` of
  `ℝ²` with `y ∘ Φ(·, v) = y + v`, `d_g(x, Φ(x, v)) ≤ |v|`, and radial curves
  `s ↦ Φ(x, s v)` integral curves of `Σₐ vₐ ∇yₐ` (`IsParallelGradientRadialAction`).
* (a-iii) `IntegralCurveLocalPullStatement` (generic): an integral curve through `ι b` of a
  field `X` that is `ι`-related to `Y`, for a local diffeomorphism `ι`, lifts near `0` to an
  integral curve of `Y` through `b`.

## The assembly (proved here)

Smoothness, orthonormality and parallelism of `y∞ ∘ val` on the slice manifolds come from the
slice smoothness clause of `PastChartIdentities'` (`contMDiff_sliceManifold_of_charts`) and the
proved `sliceSplitIdentities`. On each slice manifold `(t, n)` the action
`pastSliceFlow` is chosen among the actions with `IsParallelGradientRadialAction`; it exists at
`t < -1/2`, `n ≠ 0` by (a-i), (a-ii). The slice action `pastSliceActionOf` reads, at a point
`x` of `X_t`, the flow of the slice manifold containing `x` (identity off the regular part);
the slice-manifold dimension and point are unique (`SliceManifold.dim_eq_of_toSpaceTime_eq`),
so `pastSliceActionOf_spec` evaluates it through any representative. The fields:
`regular`, `zero`, `add`, `shift` from the action; `lipschitz` from `d_t ≤ d_{g_t}`
(`SliceManifold.edist_toSlice_le_riemannianEDistOf`) and `d_{g_t}(x, Φ(x, u)) ≤ |u|`;
`integralCurve` from (a-iii) along the slice map `ι = c.toSliceManifold`, which pulls the slice
metric back to `c.metric τ` (`localPullMetric_sliceMetric`), so pulls gradients back
(`gradientFun_localPull`). Slice manifolds of dimension `0` at times `< -1/2` are empty
(orthonormality fails in `ℝ⁰`: `pastSliceManifold_dim_ne_zero`).

## Refutation pass (checked by hand)

* (a-i) True. A point `z` of the slice manifold is regular at time `t < -1/2`; `PastSliceLines`
  gives a regular `d_t`-`1`-Lipschitz line `σ ↦ γ σ` in `X_t` through it with
  `y∞ₐ(γ σ) = y∞ₐ(z) + σ`. The slice inclusion is continuous (`continuous_sliceInclusion`, `t`
  is a left accumulation time of `(-∞, 0]`), and the slice manifolds of different dimensions are
  disjoint open pieces of `ℛ_t` (`exists_isOpen_range_val_eq`, `dim_eq_of_toSpaceTime_eq`), so
  `γ` is a continuous curve in `SliceManifold R.flow t n`. Since `d_t = d_{g_t}` locally
  (`exists_mem_nhds_edist_toSlice_eq`), a Lebesgue-number partition of `[σ, σ']` gives
  `d_{g_t}(γ σ, γ σ') ≤ |σ - σ'|`; `|∇y∞ₐ| = 1` (`sliceSplitIdentities`), so the proved
  `calibratedLineIntegralCurve` makes `γ` an integral curve of `∇y∞ₐ`. Junk: `gradientFun` is
  read only for the smooth `y∞ₐ ∘ val`; `n ≠ 0` gives `NeZero`.
* (a-ii) True: (α2b) `parallelGradientTranslation`'s proof gives `commutingFlowAction` with
  `∂ᵥΦ · b = Σ bₐ ∇yₐ`, whose radial curves are the integral curves claimed, and the distance
  bound along them. The isometry clause of (α2b) is not asked. Not vacuous (`ℝ² × N`).
* (a-iii) True: with `ψ` a local inverse of `ι` near `ι b` (a partial diffeomorphism), put
  `γ = ψ ∘ η` near `0`; by the chain rule `γ' = Dψ(X) = Dψ(Dι(Y)) = Y`. The dimensions need not
  agree as types (`m`, `k` independent; a local diffeomorphism forces `m = k` on nonempty `M`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun gradientFun_localPull)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## Vocabulary -/

section Vocabulary

/-- **An `ℝ²`-action by parallel gradients, with radial integral curves**: the action law,
`yₐ ∘ Φ(·, v) = yₐ + vₐ`, `d_g(x, Φ(x, v)) ≤ |v|`, and each radial curve `s ↦ Φ(x, s v)` is an
integral curve of `Σₐ vₐ ∇yₐ`. -/
structure IsParallelGradientRadialAction {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin 2 → M → ℝ)
    (Φ : M → EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The action law at `0`. -/
  zero : ∀ x, Φ x 0 = x
  /-- The action law. -/
  add : ∀ x v w, Φ (Φ x v) w = Φ x (v + w)
  /-- `yₐ ∘ Φ(·, v) = yₐ + vₐ`. -/
  shift : ∀ x v a, yS a (Φ x v) = yS a x + v a
  /-- Unit speed: `d_g(x, Φ(x, v)) ≤ |v|`. -/
  dist_le : ∀ x v, riemannianEDistOf g x (Φ x v) ≤ ENNReal.ofReal ‖v‖
  /-- The radial curves are integral curves of `Σₐ vₐ ∇yₐ`. -/
  integralCurve : ∀ x v, IsMIntegralCurve (fun s : ℝ => Φ x (s • v))
    (fun p => ∑ a, v a • gradientFun g (yS a) p)

variable {I : Set ℝ}

/-- **`y∞ₐ` on a slice manifold**: `y∞ₐ ∘ val`. -/
def pastSliceCoord (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) (t : ℝ) (n : ℕ)
    (a : Fin 2) (z : SliceManifold F t n) : ℝ :=
  yinf a ((z : F.regularPart) : F.SpaceTime)

/-- **The chosen action on the slice manifold `(t, n)`**: an action with
`IsParallelGradientRadialAction` for the slice metric and `y∞ ∘ val`, if one exists, and the
identity otherwise. -/
def pastSliceFlow (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) (t : ℝ) (n : ℕ) :
    SliceManifold F t n → EuclideanSpace ℝ (Fin 2) → SliceManifold F t n :=
  open Classical in
  if h : ∃ Φ, IsParallelGradientRadialAction (SliceManifold.metric F t n)
      (pastSliceCoord F yinf t n) Φ then h.choose else fun z _ => z

/-- **The slice action**: at a point `x` of `X_t` lying on a slice manifold, the chosen action
of that slice manifold; the identity elsewhere. -/
def pastSliceActionOf (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) (t : I)
    (v : EuclideanSpace ℝ (Fin 2)) (x : F.Slice t) : F.Slice t :=
  open Classical in
  if h : ∃ (n : ℕ) (z : SliceManifold F t n), ((z : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ then
    SliceManifold.toSlice t.2 (pastSliceFlow F yinf t h.choose h.choose_spec.choose v)
  else x

end Vocabulary

/-! ## The children -/

/-- **Child (a-i): complete slice gradients** (Bamler III line 7131, Theorem 15.50 completeness
at `Δ = 2`). With the binders of (S3′), on every slice manifold `SliceManifold R.flow t n` with
`t < -1/2` and `n ≠ 0`, each gradient `∇(y∞ₐ ∘ val)` of the slice metric has a global integral
curve through every point. Route: the module docstring. -/
def PastSliceGradientCompleteStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ t : ℝ, t < -1 / 2 → ∀ n : ℕ, n ≠ 0 → ∀ (a : Fin 2) (z : SliceManifold R.flow t n),
      ∃ γ : ℝ → SliceManifold R.flow t n, γ 0 = z ∧
        IsMIntegralCurve γ
          (gradientFun (SliceManifold.metric R.flow t n) (pastSliceCoord R.flow yinf t n a))

/-- **Child (a-ii, generic): complete parallel orthonormal gradients generate an `ℝ²`-action
with radial integral curves.** As (α2b) `ParallelGradientTranslationStatement`, without the
isometry clause and with the radial curves `s ↦ Φ(x, s v)` integral curves of `Σₐ vₐ ∇yₐ`. -/
def ParallelGradientRadialActionStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin 2 → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (yS a) x = 0) →
    (∀ a x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (gradientFun g (yS a))) →
    ∃ Φ : M → EuclideanSpace ℝ (Fin 2) → M, IsParallelGradientRadialAction g yS Φ

/-- **Child (a-iii, generic): integral curves lift along local diffeomorphisms.** If `ι` is a
local diffeomorphism with `Dι(Y) = X ∘ ι` and `η` is an integral curve of `X` with
`η 0 = ι b`, then near `0` there is an integral curve `γ` of `Y` through `b` with
`ι ∘ γ = η`. -/
def IntegralCurveLocalPullStatement : Prop :=
  ∀ (m k : ℕ) (M N : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] (ι : M → N), IsLocalDiffeomorph (𝓡 m) (𝓡 k) ∞ ι →
    ∀ (X : (q : N) → TangentSpace (𝓡 k) q) (Y : (p : M) → TangentSpace (𝓡 m) p),
    (∀ p, mfderiv (𝓡 m) (𝓡 k) ι p (Y p) = X (ι p)) →
    ∀ (b : M) (η : ℝ → N), η 0 = ι b → IsMIntegralCurve η X →
      ∃ γ : ℝ → M, γ 0 = b ∧ IsMIntegralCurveAt γ Y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ι (γ s) = η s

/-! ## The assembly -/

section Assembly

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The slice action through any representative**: if `z` is a point of a slice manifold over
`(t, x)`, then the slice action at `x` is the chosen action of `z`'s slice manifold. -/
theorem pastSliceActionOf_spec (yinf : Fin 2 → F.SpaceTime → ℝ) (t : I) {n : ℕ}
    (z : SliceManifold F t n) {x : F.Slice t}
    (hz : ((z : F.regularPart) : F.SpaceTime) = ⟨t, x⟩) (v : EuclideanSpace ℝ (Fin 2)) :
    (⟨t, pastSliceActionOf F yinf t v x⟩ : F.SpaceTime) =
      ((pastSliceFlow F yinf t n z v : F.regularPart) : F.SpaceTime) := by
  have key : ∀ (n' : ℕ) (z' : SliceManifold F t n'),
      ((z' : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ →
      (⟨t, SliceManifold.toSlice t.2 (pastSliceFlow F yinf t n' z' v)⟩ : F.SpaceTime) =
        ((pastSliceFlow F yinf t n z v : F.regularPart) : F.SpaceTime) := by
    intro n' z' hz'
    obtain ⟨φ, h, a, ha⟩ := z'.exists_eq_toSliceManifold
    have hφ : φ.toSpaceTime (a, ⟨t, h.1.1⟩) = ((z : F.regularPart) : F.SpaceTime) := by
      rw [hz, ← hz', ← ha]
      rfl
    have hn : n' = n := h.2.symm.trans (z.dim_eq_of_toSpaceTime_eq φ h.1.1 hφ)
    subst hn
    have hzz : z' = z := SliceManifold.ext (Subtype.ext (hz'.trans hz.symm))
    subst hzz
    exact SliceManifold.mk_toSlice t.2 _
  have hex : ∃ (n' : ℕ) (z' : SliceManifold F t n'),
      ((z' : F.regularPart) : F.SpaceTime) = ⟨t, x⟩ := ⟨n, z, hz⟩
  unfold pastSliceActionOf
  rw [dite_eq_left hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- The point form of `pastSliceActionOf_spec`. -/
theorem pastSliceActionPoint_eq (yinf : Fin 2 → F.SpaceTime → ℝ) {x : F.SpaceTime} {n : ℕ}
    (z : SliceManifold F x.time n) (hz : ((z : F.regularPart) : F.SpaceTime) = x)
    (v : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint (pastSliceActionOf F yinf) v x =
      ((pastSliceFlow F yinf x.time n z v : F.regularPart) : F.SpaceTime) :=
  pastSliceActionOf_spec yinf x.time z hz v

/-- The slice point of the slice action is `toSlice` of the chosen action. -/
theorem pastSliceActionOf_eq_toSlice (yinf : Fin 2 → F.SpaceTime → ℝ) {x : F.SpaceTime}
    {n : ℕ} (z : SliceManifold F x.time n) (hz : ((z : F.regularPart) : F.SpaceTime) = x)
    (v : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionOf F yinf x.time v x.point =
      SliceManifold.toSlice x.time.2 (pastSliceFlow F yinf x.time n z v) :=
  ((SliceManifold.toSlice_eq_iff x.time.2 _ _).2
    (pastSliceActionPoint_eq yinf z hz v).symm).symm

/-- Every regular point lies on a slice manifold of its time. -/
theorem exists_sliceManifold_of_mem_regularPart {x : F.SpaceTime} (hx : x ∈ F.regularPart) :
    ∃ (n : ℕ) (z : SliceManifold F x.time n), ((z : F.regularPart) : F.SpaceTime) = x := by
  obtain ⟨n, z, hz⟩ := SliceManifold.exists_val_eq (⟨x, hx⟩ : F.regularPart)
  exact ⟨n, z, congrArg Subtype.val hz⟩

/-- **Slice manifolds of dimension `0` are empty at times `< -1/2`**: orthonormal gradients
cannot exist in `ℝ⁰`. -/
theorem pastSliceManifold_dim_ne_zero {yinf : Fin 2 → F.SpaceTime → ℝ}
    (hids : PastChartIdentities' F yinf) {t : ℝ} (ht : t < -1 / 2) {n : ℕ}
    (z : SliceManifold F t n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨φ, h, a, -⟩ := z.exists_eq_toSliceManifold
  have h1 := (hids.1 φ t h.1.1 ht).1 0 0 a
  have hsub : ∀ w : EuclideanSpace ℝ (Fin φ.dim), w = 0 := fun w => by
    ext i
    exact absurd i.2 (by omega)
  rw [hsub (gradientFun (φ.metric t) _ a)] at h1
  have h2 := ((φ.metric t).inner a).map_zero₂ 0
  exact zero_ne_one (h2.symm.trans (h1.trans (ite_eq_left rfl)))

end Assembly

section Closer

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The slice identities at a time `< -1/2`**: `y∞ ∘ val` is smooth with orthonormal parallel
gradients on the slice manifold. -/
theorem pastSliceCoord_identities (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {yinf : Fin 2 → F.SpaceTime → ℝ} (hids : PastChartIdentities' F yinf) {t : ℝ}
    (ht : t < -1 / 2) (hIt : I ∈ 𝓝 t) (n : ℕ)
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] :
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (pastSliceCoord F yinf t n a)) ∧
    (∀ a b z, (SliceManifold.metric F t n).inner z
      (gradientFun (SliceManifold.metric F t n) (pastSliceCoord F yinf t n a) z)
      (gradientFun (SliceManifold.metric F t n) (pastSliceCoord F yinf t n b) z) =
        if a = b then 1 else 0) ∧
    ∀ a z, hessTensorAt (SliceManifold.metric F t n) (pastSliceCoord F yinf t n a) z = 0 := by
  have hsm : ∀ (c : F.RegularChart) (hc : t ∈ c.times), t ∈ interior c.times → c.dim = n →
      ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf a (c.toSpaceTime (q, ⟨t, hc⟩))) :=
    fun c hc _ _ a => hids.2.2 c t hc ht a
  obtain ⟨ho, hh⟩ := sliceSplitIdentities F hI hIn t n 2 hIt yinf
    (fun c hc _ _ _ => hids.1 c t hc ht) hsm
  exact ⟨fun a => contMDiff_sliceManifold_of_charts F hIt (yinf a)
    fun c hc h hn => hsm c hc h hn a, ho, hh⟩

/-- The interval hypotheses of `(-∞, 0]` at a time `t < -1/2`, read through `R.times = Iic 0`. -/
theorem past_times_props {J : Set ℝ} (hJ : J = Iic 0) {t : ℝ} (ht : t < -1 / 2) :
    J.OrdConnected ∧ J.Nontrivial ∧ J ∈ 𝓝 t := by
  subst hJ
  exact ⟨ordConnected_Iic, ⟨-1, by norm_num, 0, by simp, by norm_num⟩,
    Iic_mem_nhds (by linarith)⟩

/-- **The chosen slice action has `IsParallelGradientRadialAction`** at times `< -1/2` in
dimension `n ≠ 0`, by (a-i) and (a-ii). -/
theorem pastSliceFlow_spec (hA : PastSliceGradientCompleteStatement'.{u})
    (hB : ParallelGradientRadialActionStatement.{u}) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H) (htimes : R.times = Iic 0)
    (yinf : Fin 2 → R.flow.SpaceTime → ℝ) (hids : PastChartIdentities' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLines R.flow yinf) {t : ℝ} (ht : t < -1 / 2) {n : ℕ} (hn : n ≠ 0) :
    IsParallelGradientRadialAction (SliceManifold.metric R.flow t n)
      (pastSliceCoord R.flow yinf t n) (pastSliceFlow R.flow yinf t n) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes ht
  obtain ⟨hsm, horth, hpar⟩ := pastSliceCoord_identities hI hIn hids ht hIt n
  have hex := hB n (SliceManifold R.flow t n) (SliceManifold.metric R.flow t n)
    (pastSliceCoord R.flow yinf t n) hsm horth hpar
    (hA R hconc htimes yinf hids hcont hlines t ht n hn)
  unfold pastSliceFlow
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **(S3′-a) over its three children** (a-i), (a-ii), (a-iii). -/
theorem pastSliceActionCore'_of_children (hA : PastSliceGradientCompleteStatement'.{u})
    (hB : ParallelGradientRadialActionStatement.{u}) (hC : IntegralCurveLocalPullStatement.{u}) :
    PastSliceActionCoreStatement'.{u} := by
  intro R H hconc htimes yinf hids hcont hlines
  have hspec := fun {t : ℝ} (ht : t < -1 / 2) {n : ℕ} (hn : n ≠ 0) =>
    pastSliceFlow_spec hA hB R hconc htimes yinf hids hcont hlines ht hn
  refine ⟨pastSliceActionOf R.flow yinf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- regular
    intro x hx v
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    rw [pastSliceActionPoint_eq yinf z hz v]
    exact (pastSliceFlow R.flow yinf x.time n z v : R.flow.regularPart).2
  · -- zero
    intro x hx
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifold_dim_ne_zero hids hx.2 z
    rw [pastSliceActionOf_eq_toSlice yinf z hz, (hspec hx.2 hn).zero]
    exact (SliceManifold.toSlice_eq_iff x.time.2 z x.point).2 hz
  · -- add
    intro x hx v w
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifold_dim_ne_zero hids hx.2 z
    set z' := pastSliceFlow R.flow yinf x.time n z w with hz'
    have hz'x : ((z' : R.flow.regularPart) : R.flow.SpaceTime) =
        ⟨x.time, pastSliceActionOf R.flow yinf x.time w x.point⟩ :=
      (pastSliceActionOf_spec yinf x.time z hz w).symm
    have h1 := pastSliceActionOf_spec yinf x.time z' hz'x v
    have h2 := pastSliceActionOf_spec yinf x.time z hz (v + w)
    rw [hz', (hspec hx.2 hn).add, add_comm w v, ← h2] at h1
    exact (eq_of_heq (SpaceTime.mk.inj h1).2).symm
  · -- lipschitz
    intro x hx
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifold_dim_ne_zero hids hx.2 z
    refine LipschitzWith.of_edist_le fun v w => ?_
    simp only [pastSliceActionOf_eq_toSlice yinf z hz]
    refine (SliceManifold.edist_toSlice_le_riemannianEDistOf x.time.2 _ _).trans ?_
    have hw : pastSliceFlow R.flow yinf x.time n z w = pastSliceFlow R.flow yinf x.time n
        (pastSliceFlow R.flow yinf x.time n z v) (w - v) := by
      rw [(hspec hx.2 hn).add, add_sub_cancel]
    rw [hw, edist_dist, dist_eq_norm, ← norm_neg, neg_sub]
    exact (hspec hx.2 hn).dist_le _ _
  · -- shift
    intro x hx v a
    obtain ⟨n, z, hz⟩ := exists_sliceManifold_of_mem_regularPart hx.1
    have hn := pastSliceManifold_dim_ne_zero hids hx.2 z
    rw [pastSliceActionPoint_eq yinf z hz v]
    have h := (hspec hx.2 hn).shift z v a
    simp only [pastSliceCoord, hz] at h
    exact h
  · -- integralCurve
    intro c τ hτ hτ' b v
    set ι := c.toSliceManifold hτ rfl with hι
    have hloc := c.isLocalDiffeomorph_toSliceManifold hτ (rfl : c.dim = c.dim)
    have hn := pastSliceManifold_dim_ne_zero hids hτ' (ι b)
    have hfl := hspec hτ' hn
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
    obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes hτ'
    obtain ⟨hsm, -, -⟩ := pastSliceCoord_identities hI hIn hids hτ' hIt c.dim
    have hgrad : ∀ (a : Fin 2) (p : c.Carrier),
        gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) p =
          (hloc.mfderivToContinuousLinearEquiv (by simp) p).symm
            (gradientFun (SliceManifold.metric R.flow τ c.dim)
              (pastSliceCoord R.flow yinf τ c.dim a) (ι p)) := by
      intro a p
      have h := gradientFun_localPull (SliceManifold.metric R.flow τ c.dim) ι hloc
        (pastSliceCoord R.flow yinf τ c.dim a) p ((hsm a).mdifferentiableAt (by simp))
      rw [c.localPullMetric_sliceMetric hτ rfl] at h
      exact h
    have hrel : ∀ p, mfderiv (𝓡 c.dim) (𝓡 c.dim) ι p
        (pastChartSliceField R.flow yinf c hτ.1 v p) =
          ∑ a, v a • gradientFun (SliceManifold.metric R.flow τ c.dim)
            (pastSliceCoord R.flow yinf τ c.dim a) (ι p) := by
      intro p
      rw [← hloc.mfderivToContinuousLinearEquiv_coe (by simp) p]
      simp only [pastChartSliceField, hgrad, map_sum, map_smul, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨γ, hγ0, hγ, hev⟩ := hC c.dim c.dim c.Carrier (SliceManifold R.flow τ c.dim) ι hloc
      _ _ hrel b (fun s => pastSliceFlow R.flow yinf τ c.dim (ι b) (s • v))
      (by simp only [zero_smul, hfl.zero]) (hfl.integralCurve (ι b) v)
    refine ⟨γ, hγ0, hγ, hev.mono fun s hs => ?_⟩
    rw [pastSliceActionPoint_eq yinf (x := c.toSpaceTime (b, ⟨τ, hτ.1⟩)) (ι b) rfl]
    exact (congrArg (fun w : SliceManifold R.flow τ c.dim =>
      ((w : R.flow.regularPart) : R.flow.SpaceTime)) hs).symm

end Closer

end RicciFlow.Bamler.Structure
