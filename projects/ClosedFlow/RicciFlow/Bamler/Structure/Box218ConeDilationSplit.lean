/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfScalarZeroSplit
import RicciFlow.Bamler.Structure.HomothetyFlowVolumeSplit
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # Box 2.18, (R6a) `Box218ConeDilationStatement`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.770 ("`∇²(r²/2) = g_X`"): the radial
dilations `δ_λ` of `X` about the vertex `x₀`.

*Truth check of the regularity clause.* The docstring of (R6a) argues completeness of the
outward flow on `ℛ_X` from dilation invariance of the singular set, which is circular. The
clause itself is not: `range ι` is exactly the set of regular points
(`SingularSpaceStructure.regular_subset_range`, Definition 2.15 maximality), and a surjective
`λ`-homothety `T` of `X` maps regular points to regular points (compose an open local isometry
`ι : (ℛ_X, g_X) → X` with `T`, and rescale the metric to `λ² g_X`). Proved here,
`singularSpaceData_homothety_mem_range` (Dil-5); so the regularity clause follows from the
homothety, identity and group-law clauses (`isConeDilationFamily_of_core`), and no weakened
sibling is needed.

*Split.* `δ_λ`, `λ ≤ 1`, is the extension to `X` of the contracting flow `Φ_τ` (`τ = -log λ`) of
`W = -2∇f'` on the good set `G = ι{a : Φ_τ a defined for all τ ≥ 0}`, and `δ_λ`, `λ > 1`, is
its inverse:

* (Dil-1) `Box218ContractingFlowHomothetyStatement`: on `G`, `Φ` is a semigroup of
  `e^{-τ}`-homotheties of `d`, `Φ_0 = id`, with the ray identity (over (Hv-2)
  `HomothetyFlowConformalStatement` and `dim_𝓜 𝒮_X ≤ n - 4`);
* (Dil-2) `Box218ContractingFlowDenseStatement`: `G` and every `Φ_τ(G)` are dense in `X`;
* (Dil-3/4) `HomothetySemigroupExtensionStatement`: generic complete metric spaces; a dense
  contracting homothety semigroup with the ray identity extends to a dilation family; proved
  here over (Dil-4) `HomothetySemigroupInverseStatement` (inverse, group law, ray identity),
  with (Dil-3) the extension of one homothety from a dense set proved
  (`exists_homothety_extension_of_dense`);
* (Dil-5) proved here.

*Model.* `X = ℝⁿ/Γ`, `f' = |x|²/4`, `x₀ = 0`: `Φ_τ x = e^{-τ} x`, `G = ℛ_X = Φ_τ(G)`,
`δ_λ x = λ x`; every child holds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Generic: the metric part of a dilation family, and regularity (Dil-5) -/

/-- **The metric clauses of a dilation family** about `x₀`: `λ`-homotheties, `δ_1 = id`, the
group law and the ray identity (`IsConeDilationFamily` without the fixed-point clause, which
follows from the ray identity, and without the regularity clause, which follows from
Definition 2.15, `isConeDilationFamily_of_core`). -/
def IsConeDilationCore {X : Type} [MetricSpace X] (x₀ : X) (δ : ℝ → X → X) : Prop :=
  (∀ lam : ℝ, 0 < lam → ∀ x y : X, dist (δ lam x) (δ lam y) = lam * dist x y) ∧
  (∀ x : X, δ 1 x = x) ∧
  (∀ lam mu : ℝ, 0 < lam → 0 < mu → ∀ x : X, δ lam (δ mu x) = δ (lam * mu) x) ∧
  ∀ lam mu : ℝ, 0 < lam → 0 < mu → ∀ x : X, dist (δ lam x) (δ mu x) = |lam - mu| * dist x₀ x

/-- **(Dil-5) Homotheties preserve the regular part.** If `T` is a `λ`-homothety of `X`
(`λ > 0`) with a continuous two-sided inverse, then `T` maps `ι(ℛ_X)` into `ι(ℛ_X)`: `T ∘ ι`
is an open local isometry from `(ℛ_X, λ² g_X)`, so `T (ι a)` is a regular point, and regular
points lie in `range ι` (Definition 2.15, maximality). -/
theorem singularSpaceData_homothety_mem_range {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) {T S : X → X} {lam : ℝ} (hlam : 0 < lam)
    (hT : ∀ x y : X, dist (T x) (T y) = lam * dist x y) (hS : Continuous S)
    (hTS : ∀ x, T (S x) = x) (hST : ∀ x, S (T x) = x) (a : reg.R) :
    T (reg.ι a) ∈ range reg.ι := by
  apply reg.singular.regular_subset_range
  refine ⟨reg.R, inferInstance, inferInstance, inferInstance, inferInstance,
    scaleMetric (lam ^ 2) (pow_pos hlam 2) reg.g, T ∘ reg.ι, ?_, ?_, mem_range_self a⟩
  · exact (IsOpenMap.of_inverse hS hTS hST).comp reg.singular.isOpenEmbedding.isOpenMap
  · intro p
    refine ⟨univ, Filter.univ_mem, fun a _ b _ => ?_⟩
    rw [edistOf_scale, Real.sqrt_sq hlam.le, ← reg.singular.edist_eq a b]
    simp only [Function.comp_apply, edist_dist, hT, ENNReal.ofReal_mul hlam.le]

/-- **The full dilation family from its metric clauses** (Dil-5 and the fixed point). -/
theorem isConeDilationFamily_of_core {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) {x₀ : X} {δ : ℝ → X → X} (h : IsConeDilationCore x₀ δ) :
    IsConeDilationFamily reg.ι x₀ δ := by
  obtain ⟨hhom, hone, hgrp, hray⟩ := h
  have hfix : ∀ lam : ℝ, 0 < lam → δ lam x₀ = x₀ := by
    intro lam hlam
    have h0 := hray lam 1 hlam one_pos x₀
    rw [dist_self, mul_zero, dist_eq_zero, hone] at h0
    exact h0
  refine ⟨hhom, hfix, hone, hgrp, fun lam hlam a => ?_, hray⟩
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hcont : Continuous (δ lam⁻¹) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal lam⁻¹) fun x y =>
      le_of_eq (by rw [hhom _ hinv x y, Real.coe_toNNReal _ hinv.le])).continuous
  exact singularSpaceData_homothety_mem_range reg hlam (hhom lam hlam) hcont
    (fun x => by rw [hgrp _ _ hlam hinv, mul_inv_cancel₀ hlam.ne', hone])
    (fun x => by rw [hgrp _ _ hinv hlam, inv_mul_cancel₀ hlam.ne', hone]) a

/-! ## Generic child (Dil-3/4): extension of a dense contracting homothety semigroup -/

/-- **A contracting homothety semigroup on `G`** about `x₀`: `Φ_τ`, `τ ≥ 0`, maps `G` to `G`,
`Φ_0 = id`, `Φ_τ Φ_σ = Φ_{τ+σ}`, `Φ_τ` is an `e^{-τ}`-homothety of `d` on `G`, and the ray
identity `d(Φ_τ x, Φ_σ x) = |e^{-τ} - e^{-σ}| d(x₀, x)` holds on `G`. -/
def IsContractingSemigroupOn {X : Type} [MetricSpace X] (x₀ : X) (G : Set X)
    (Φ : ℝ → X → X) : Prop :=
  (∀ τ : ℝ, 0 ≤ τ → MapsTo (Φ τ) G G) ∧
  (∀ x ∈ G, Φ 0 x = x) ∧
  (∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x ∈ G, Φ τ (Φ σ x) = Φ (τ + σ) x) ∧
  (∀ τ : ℝ, 0 ≤ τ → ∀ x ∈ G, ∀ y ∈ G,
    dist (Φ τ x) (Φ τ y) = Real.exp (-τ) * dist x y) ∧
  ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x ∈ G,
    dist (Φ τ x) (Φ σ x) = |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x

/-- **Child (Dil-3/4): extension of a dense contracting semigroup to a dilation family.**
Generic: in a complete metric space, if `G` and every `Φ_τ(G)` (`τ ≥ 0`) are dense and `Φ` is a
contracting homothety semigroup on `G` about `x₀`, then there is a dilation family about `x₀`.
*Why true:* for `λ ∈ (0, 1]` let `δ_λ` be the unique continuous extension of `Φ_{-log λ}|_G`
(a `λ`-homothety on the dense `G`, hence uniformly continuous; `X` complete); it is a
`λ`-homothety of `X` (two continuous functions of `(x, y)` agree on the dense `G × G`). Its
image is complete, hence closed, and contains the dense `Φ_τ(G)`, so `δ_λ` is bijective; for
`λ > 1` put `δ_λ = (δ_{1/λ})⁻¹`, a `λ`-homothety. `δ_1 = id` from `Φ_0 = id` on `G`. The group
law holds for `λ, μ ≤ 1` on `G` (semigroup, `Φ` maps `G` to `G`), hence on `X`, and the other
sign cases follow by inverting (e.g. `λ ≤ 1 < μ`, `λμ ≤ 1`: `δ_{λμ} δ_{1/μ} = δ_λ`). The ray
identity holds for `λ, μ ≤ 1` on `G`, hence on `X`; it fixes `x₀`, so `d(x₀, δ_ν x) = ν d(x₀, x)`,
and for `ν = max(λ, μ) > 1`, `z = δ_ν x`: `d(δ_λ x, δ_μ x) = d(δ_{λ/ν} z, δ_{μ/ν} z)
= |λ - μ| ν⁻¹ d(x₀, z) = |λ - μ| d(x₀, x)`.
*Model:* `X = ℝⁿ`, `G = ℝⁿ`, `Φ_τ x = e^{-τ} x`, `δ_λ x = λ x`.
*Size:* 150–250 lines; split into (Dil-3) the extension of one homothety from a dense set
(`IsDenseInducing.extend`, `Continuous.ext_on`; ≤ 60 lines) and (Dil-4) the inverse, group law
and ray identity. -/
def HomothetySemigroupExtensionStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x₀ : X) (G : Set X) (Φ : ℝ → X → X),
    (Dense G ∧ ∀ τ : ℝ, 0 ≤ τ → Dense (Φ τ '' G)) →
    IsContractingSemigroupOn x₀ G Φ → ∃ δ : ℝ → X → X, IsConeDilationCore x₀ δ

/-- **(Dil-3) Extension of a homothety from a dense set.** In a complete metric space, a map
that is a `λ`-homothety on a dense set `G` (`λ ≥ 0`) agrees on `G` with a `λ`-homothety of `X`:
the uniformly continuous extension of `h|_G`; the identity passes from the dense `G × G`. -/
theorem exists_homothety_extension_of_dense {X : Type} [MetricSpace X] [CompleteSpace X]
    {G : Set X} (hG : Dense G) {h : X → X} {lam : ℝ} (hlam : 0 ≤ lam)
    (hh : ∀ x ∈ G, ∀ y ∈ G, dist (h x) (h y) = lam * dist x y) :
    ∃ H : X → X, (∀ x y : X, dist (H x) (H y) = lam * dist x y) ∧ EqOn H h G := by
  have hui : IsUniformInducing (Subtype.val : G → X) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hdr : DenseRange (Subtype.val : G → X) := hG.denseRange_val
  have hlip : LipschitzWith (Real.toNNReal lam) (fun x : G => h x) :=
    LipschitzWith.of_dist_le_mul fun x y => le_of_eq (by
      rw [Real.coe_toNNReal _ hlam, Subtype.dist_eq]; exact hh x x.2 y y.2)
  let H : X → X := (hui.isDenseInducing hdr).extend fun x : G => h x
  have hHc : Continuous H :=
    (uniformContinuous_uniformly_extend hui hdr hlip.uniformContinuous).continuous
  have hHeq : EqOn H h G := fun x hx =>
    uniformly_extend_of_ind hui hdr hlip.uniformContinuous ⟨x, hx⟩
  refine ⟨H, fun x y => ?_, hHeq⟩
  have hext := Continuous.ext_on (hG.prod hG)
    (f := fun p : X × X => dist (H p.1) (H p.2)) (g := fun p : X × X => lam * dist p.1 p.2)
    ((hHc.comp continuous_fst).dist (hHc.comp continuous_snd))
    (continuous_const.mul (continuous_fst.dist continuous_snd)) fun p hp => by
      change dist (H p.1) (H p.2) = lam * dist p.1 p.2
      rw [hHeq hp.1, hHeq hp.2]
      exact hh _ hp.1 _ hp.2
  exact congrFun hext (x, y)

/-- **Child (Dil-4): inverse, group law and ray identity.** Generic: as
`HomothetySemigroupExtensionStatement`, given in addition `e^{-τ}`-homotheties `H_τ` of `X`
(`τ ≥ 0`) agreeing with `Φ_τ` on `G` (the extensions of (Dil-3)).
*Why true:* as for `HomothetySemigroupExtensionStatement`, with `δ_λ = H_{-log λ}` for
`λ ≤ 1` and `δ_λ = (H_{log λ})⁻¹` for `λ > 1` (surjective: complete, hence closed, image
containing the dense `Φ_τ(G)`); group law and ray identity on `G`, by continuity on `X`, and by
inversion in the other cases. *Model:* `ℝⁿ`, `H_τ x = e^{-τ} x`. *Size:* 120–200 lines. -/
def HomothetySemigroupInverseStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x₀ : X) (G : Set X) (Φ H : ℝ → X → X),
    (Dense G ∧ ∀ τ : ℝ, 0 ≤ τ → Dense (Φ τ '' G)) →
    IsContractingSemigroupOn x₀ G Φ →
    (∀ τ : ℝ, 0 ≤ τ → ∀ x y : X, dist (H τ x) (H τ y) = Real.exp (-τ) * dist x y) →
    (∀ τ : ℝ, 0 ≤ τ → EqOn (H τ) (Φ τ) G) → ∃ δ : ℝ → X → X, IsConeDilationCore x₀ δ

/-- **(Dil-3/4) from (Dil-4)**, with (Dil-3) proved. -/
theorem homothetySemigroupExtension_of_inverse (h4 : HomothetySemigroupInverseStatement) :
    HomothetySemigroupExtensionStatement := by
  intro X _ _ x₀ G Φ hd hs
  have hex : ∀ τ : ℝ, ∃ Hτ : X → X, 0 ≤ τ →
      (∀ x y : X, dist (Hτ x) (Hτ y) = Real.exp (-τ) * dist x y) ∧ EqOn Hτ (Φ τ) G := by
    intro τ
    by_cases hτ : 0 ≤ τ
    · obtain ⟨Hτ, h1, h2⟩ :=
        exists_homothety_extension_of_dense hd.1 (Real.exp_pos _).le (hs.2.2.2.1 τ hτ)
      exact ⟨Hτ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hτ⟩
  choose H hH using hex
  exact h4 X x₀ G Φ H hd hs (fun τ hτ => (hH τ hτ).1) (fun τ hτ => (hH τ hτ).2)

/-! ## The contracting flow of `W = -2∇f'` on `X` -/

open Classical in
/-- **The contracting flow transported to `X`**: `ι (Φ_τ a)` at `x = ι a`, where `Φ_τ` is the
time-`τ` map of `W = -2∇f'` (`homothetyFlowMap`), and `x` at singular points. -/
def box218ContractingFlowX {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (τ : ℝ) (x : X) : X :=
  if h : x ∈ range reg.ι then reg.ι (homothetyFlowMap reg.g f τ h.choose) else x

/-- **The good set `G`**: the images of the regular points whose `W`-flow line exists on
`[0, τ]` for every `τ ≥ 0`. -/
def box218ContractingGood {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) : Set X :=
  reg.ι '' {a | ∀ τ : ℝ, 0 ≤ τ → a ∈ homothetyFlowDomain reg.g f τ}

/-- **Child (Dil-1): the contracting flow is a homothety semigroup on `G`.** Under (Hv-2)
`HomothetyFlowConformalStatement`, the hypothesis of Theorem 2.18 with (b), (c), the hypotheses
of (R6a) and `dim_𝓜 𝒮_X ≤ n - 4` (`Box218MinkowskiStatement`): `IsContractingSemigroupOn x₀ G Φ`
for `G = box218ContractingGood`, `Φ = box218ContractingFlowX`.
*Source:* behind l.770 (`∇²f = g/2`, l.767).
*Why true:* `MapsTo`, `Φ_0 = id` (`homothetyFlowMap_zero`, `ι` injective) and the semigroup
law (uniqueness (Hv-1) of flow lines) are formal. As in (R5), `|∇f'|² = f' - c`, so
`W = -r∇r` with `|∇r| = 1` (`r = d(x₀, ·)`): along a flow line `r` is multiplied by `e^{-τ}` and
the speed is `r`, so `d(Φ_τ x, Φ_σ x) ≤ |e^{-τ} - e^{-σ}| r(x)`, with equality by the triangle
inequality through `r`. Homothety: (Hv-2) gives `Φ_τ^* g = e^{-2τ} g` on the open `D_τ`, so
`Φ_τ` scales the length of curves in `ℛ_X ∩ ⋂ D_σ`; `d|_{ℛ_X} = d_g` (clause 3) and almost
minimizing curves between points of `G` can be taken in `G` (its complement in `ℛ_X` lies in
the inward shadow of `𝒮_X`, of Minkowski codimension `≥ 3`), giving `≤`; the inverse
(expanding) flow on `Φ_τ(G)` gives `≥`.
*Model:* `ℝⁿ/Γ`: `Φ_τ x = e^{-τ} x`, a homothety; both identities hold.
*Size:* 400–700 lines; split next (formal part; ray identity; homothety `≤`; homothety `≥`). -/
def Box218ContractingFlowHomothetyStatement : Prop :=
  HomothetyFlowConformalStatement →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      IsContractingSemigroupOn x₀ (box218ContractingGood reg f) (box218ContractingFlowX reg f)

/-- **Child (Dil-2): density of the good set and of its flow images.** Same hypotheses as
(Dil-1) without (Hv-2): `G` is dense in `X`, and so is `Φ_τ(G)` for every `τ ≥ 0`.
*Why true:* `ℛ_X` is dense (clause 2) and open sets of `ℛ_X` have positive volume (clause 4);
the inward escape set `ℛ_X ∖ G` is null (the escape analysis of the radial field, J485/J487,
reparametrized from `-∇r` to `W = -r∇r`), so `G` is dense. For `Φ_τ(G)`: `Φ_τ(G) ⊇ G ∖ E_τ`,
`E_τ` the set of points whose expanding flow line (of `-W`) leaves `ℛ_X` before time `τ`
(`b ∉ E_τ` gives `b = Φ_τ(Ψ_τ b)` with `Ψ_τ b ∈ G`), and `E_τ` is null by the same capture
argument (volume scaling `e^{nτ}` of the expanding flow and `dim_𝓜 𝒮_X ≤ n - 4`).
*Model:* `ℝⁿ/Γ`: `G = Φ_τ(G) = ℛ_X`.
*Size:* 300–500 lines; split next (density of `G`; null expanding escape set). -/
def Box218ContractingFlowDenseStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      Dense (box218ContractingGood reg f) ∧
        ∀ τ : ℝ, 0 ≤ τ → Dense (box218ContractingFlowX reg f τ '' box218ContractingGood reg f)

/-! ## Glue -/

/-- **(R6a) `Box218ConeDilationStatement`** over `dim_𝓜 𝒮_X ≤ n - 4` (hmink), (Hv-2), (Dil-1),
(Dil-2) and the generic (Dil-3/4); the regularity clause (Dil-5) is proved. -/
theorem box218ConeDilation_of_children (hmink : Box218MinkowskiStatement)
    (hconf : HomothetyFlowConformalStatement) (hhom : Box218ContractingFlowHomothetyStatement)
    (hdense : Box218ContractingFlowDenseStatement) (hext : HomothetySemigroupExtensionStatement) :
    Box218ConeDilationStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet f x₀ c hhess hfc
  have hm := hmink L W hW hI X Sm reg hiff
  have : CompleteSpace X := reg.singular.complete
  obtain ⟨δ, hδ⟩ := hext X x₀ (box218ContractingGood reg f) (box218ContractingFlowX reg f)
    (hdense L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm)
    (hhom hconf L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm)
  exact ⟨δ, isConeDilationFamily_of_core reg hδ⟩

/-- **(R6a)** over hmink, (Hv-2), (Dil-1), (Dil-2) and (Dil-4); (Dil-3) and (Dil-5) proved. -/
theorem box218ConeDilation_of_openChildren (hmink : Box218MinkowskiStatement)
    (hconf : HomothetyFlowConformalStatement) (hhom : Box218ContractingFlowHomothetyStatement)
    (hdense : Box218ContractingFlowDenseStatement) (h4 : HomothetySemigroupInverseStatement) :
    Box218ConeDilationStatement :=
  box218ConeDilation_of_children hmink hconf hhom hdense
    (homothetySemigroupExtension_of_inverse h4)

end RicciFlow.Bamler.Structure
