/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfScalarZeroSplit
import RicciFlow.Bamler.Structure.Box218ScalarScaledTransferSplit

/-! # Box 2.18, child (R2) of `hrigid`: the shrinker potential on `ℛ_X`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), the first soliton identity of (2.19)
(l.750–752: `Ric + ∇²f - g / (2τ) = 0` on `ℛ`, `τ = -t`, `dν = (4πτ)^{-n/2} e^{-f} dg`), and
2.18(b), (c) (l.762–765: `φ_t(ℛ_t) = ℛ_X`, `φ_t^* g_X = |t|⁻¹ g_t` on `ℛ_t`).

`Box218ShrinkerPotentialStatement` (`Box218ConeOfScalarZeroSplit.lean`, frozen) is closed here
(`box218ShrinkerPotential_of_children`) over two named children:

* (P2-1) `Box218FlowSolitonPotentialStatement` (flow side, (2.19)): under constant Nash entropy
  there is one function `f` on the limit spacetime whose restriction to every time slice of
  every chart of the regular atlas is smooth and satisfies `Ric + ∇²f = g_s / (2|s|)`;
* (P2-2) `Box218ScaledLocalIsometrySolitonStatement` (generic): a locally `√c`-scaled isometry
  `ψ : (C, g') → (R, g)` transports `Ric_{g'} + ∇²h = g' / (2c)` to `Ric_g + ∇²F = g / 2` for
  any `F` with `F ∘ ψ = h`, and `F` is smooth at every point of `ψ(C)`.
  It is proved (`box218ScaledLocalIsometrySoliton_of_identity`) over (P2-2b)
  `Box218ScaledLocalIsometrySolitonIdentityStatement` (the identity, open) and (P2-2a)
  `Box218ScaledLocalIsometrySmoothStatement` (smoothness, proved:
  `box218ScaledLocalIsometrySmooth`). Open leaves of R2: (P2-1) and (P2-2b)
  (`box218ShrinkerPotential_of_openChildren`).

The proved children of `Box218ScalarScaledTransferSplit.lean` are used directly:
`box218RegularChartThrough` (every `a ∈ ℛ_X` is seen by a chart at any given time) and
`box218RegularChartDim` (such a chart has dimension `n`).

*Glue.* Fix one time `t₀ ∈ (-T_∞, 0)` and put `f'(a) = f(t₀, φ_{t₀}⁻¹(ι a))`. For `a ∈ ℛ_X`, take
a chart `φ` through `φ_{t₀}⁻¹(ι a)` at chart time `s = t₀` and the map `ψ` of 2.18(c); then
`f' ∘ ψ = f(φ(·, s))` (chart maps preserve time, `φ_{t₀}⁻¹ ∘ φ_{t₀} = id`), `ψ p = a`, and
(P2-2) with `c = |s|` gives smoothness of `f'` at `a` and the soliton identity at `a`.

*Models checked.* `X = ℝⁿ/Γ` (static Gaussian shrinker, `ν_t = (4πτ)^{-n/2} e^{-|x|²/4τ}`):
`f(t, x) = |x|² / (4|t|)`, `∇²f = g / (2|t|)`, `Ric = 0`, `ψ = |s|^{-1/2} ·`,
`f' = |x|² / 4`; both children hold. `n = 1`: `Ric = 0`, the same formulas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

universe u v

/-! ## Children -/

/-- **Child (P2-1): the soliton potential on the regular part (Bamler III (2.19)).** If the
pointed Nash entropy of the limit is constant (`= W` on `(0, T_∞)`), there is a function `f` on
the limit spacetime such that, for every chart `φ` of the regular atlas `ℛ` and every chart time
`s`, `p ↦ f(φ(p, s))` is smooth and `Ric_{g_s} + ∇²_{g_s} f = g_s / (2|s|)` on the chart slice.
*Source:* Theorem 2.18, (2.19) first identity, l.748–752 (`τ = -t`,
`dν = (4πτ)^{-n/2} e^{-f} dg` on `ℛ`); proof via Theorem 15.69 (equality in Perelman's
monotonicity for the limit of the conjugate heat kernels), l.7651.
*Why true:* on `ℛ` the limit conjugate heat flow has a smooth positive density
`K = (4πτ)^{-n/2} e^{-f}` (regular part, Theorems 2.4/2.5 and Bamler II Theorem 9.12 for the
smooth convergence on `ℛ`); constant Nash entropy forces the vanishing of the integrand of
`d/dτ 𝒩 = -∫ 2τ |Ric + ∇²f - g/(2τ)|² dν`, hence the identity at every regular point, and chart
slices are isometric to open pieces of `(ℛ_s, g_s)` with `τ = -s = |s|` (chart times are
negative). Off `ℛ`, `f` is arbitrary.
*Model:* static `ℝⁿ/Γ`, `f(t, x) = |x|²/(4|t|)`, `∇²f = g/(2|t|)`, `Ric = 0`; `n = 1` the same.
*Size:* large (the smooth density of `ν` on `ℛ` and the equality case passed to the limit);
split next: (i) smooth positive density of `ν_t` on `ℛ_t`, (ii) the Nash-entropy derivative
formula on the limit, (iii) equality case ⇒ identity. -/
def Box218FlowSolitonPotentialStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∃ f : L.flow.SpaceTime → ℝ, ∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times,
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (fun p : φ.Carrier => f (φ (p, s)).val) ∧
      ∀ (p : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) p),
        ricciTensor (φ.metric s) p v w +
            hessFun (φ.metric s) (fun q : φ.Carrier => f (φ (q, s)).val) p v w =
          (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p v w

/-- **Child (P2-2): a scaled local isometry transports the shrinker identity (generic).** Let
`C`, `R` be smooth manifolds of the same positive dimension `n` with metrics `g'`, `g`, let
`c > 0`, and let `ψ : C → R` satisfy, near every point, `d_{g'}(a, b) = √c · d_g(ψ a, ψ b)`.
If `h : C → ℝ` is smooth with `Ric_{g'} + ∇²_{g'} h = g' / (2c)` and `F : R → ℝ` satisfies
`F ∘ ψ = h`, then at every `ψ p`, `F` is smooth and `Ric_g + ∇²_g F = g / 2`.
*Source:* Theorem 2.18(c), l.765 (`φ_t^* g_X = |t|⁻¹ g_t`), applied to (2.19).
*Why true:* by local Myers–Steenrod (`isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq`
for `c⁻¹ g'`, as in `box218ScaledLocalIsometryScalar`) `ψ` restricts near `p` to a
diffeomorphism `Φ` onto an open neighbourhood of `ψ p` with `Φ^* g = c⁻¹ g'`; there
`F = h ∘ Φ⁻¹` is smooth. `Ric` and `∇²` are natural under the isometry `Φ` and invariant under
the constant rescaling `g' ↦ c⁻¹ g'` (same Levi-Civita connection), so
`Ric_g + ∇²_g F = Φ_*(Ric_{g'} + ∇²_{g'} h) = Φ_*(g' / (2c)) = g / 2` at `ψ p`.
*Model:* `ψ = c^{-1/2} · : ℝⁿ → ℝⁿ`, `h = |x|²/(4c)`, `F = |y|²/4`. `n = 1`: `Ric = 0`,
`h'' = 1/(2c)`, `F'' = 1/2`.
*Size:* 150–300 lines (smoothness of `F` at `ψ p` ~40; naturality of `hessFun` and
`ricciTensor` under a partial diffeomorphism and their scale invariance, the rest). -/
def Box218ScaledLocalIsometrySolitonStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {C : Type u} {R : Type v} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
    [IsManifold (𝓡 n) ∞ R] [T2Space R] [SigmaCompactSpace R]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (c : ℝ)
    (_hc : 0 < c) (ψ : C → R), m = n →
    (∀ q, ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g (ψ a) (ψ b)) →
    ∀ (h : C → ℝ) (F : R → ℝ), ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ h → (∀ q, F (ψ q) = h q) →
    (∀ (q : C) (v w : TangentSpace (𝓡 m) q),
      ricciTensor g' q v w + hessFun g' h q v w = (c⁻¹ / 2) * g'.inner q v w) →
    ∀ p : C, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ F (ψ p) ∧
      ∀ v w : TangentSpace (𝓡 n) (ψ p),
        ricciTensor g (ψ p) v w + hessFun g F (ψ p) v w = (1 / 2) * g.inner (ψ p) v w

/-- **Child (P2-2a): smoothness of the transported potential (generic).** Under the
hypotheses of (P2-2) without the soliton identity: if `h : C → ℝ` is smooth and `F ∘ ψ = h`,
then `F` is smooth at every `ψ p`.
*Why true:* `ψ` is a local diffeomorphism at `p` (local Myers–Steenrod for `c⁻¹ g'`), and near
`ψ p`, `F = F ∘ ψ ∘ ψ⁻¹_loc = h ∘ ψ⁻¹_loc`. Proved below (`box218ScaledLocalIsometrySmooth`). -/
def Box218ScaledLocalIsometrySmoothStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {C : Type u} {R : Type v} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
    [IsManifold (𝓡 n) ∞ R] [T2Space R] [SigmaCompactSpace R]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (c : ℝ)
    (_hc : 0 < c) (ψ : C → R), m = n →
    (∀ q, ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g (ψ a) (ψ b)) →
    ∀ (h : C → ℝ) (F : R → ℝ), ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ h → (∀ q, F (ψ q) = h q) →
    ∀ p : C, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ F (ψ p)

/-- **Child (P2-2b): the transported shrinker identity (generic).** Under the hypotheses of
(P2-2): `Ric_g + ∇²_g F = g / 2` at every `ψ p`.
*Source:* Theorem 2.18(c), l.765, applied to (2.19).
*Why true:* near `p`, `ψ` is a diffeomorphism `Φ` onto an open neighbourhood of `ψ p` with
`Φ^* g = c⁻¹ g'` (local Myers–Steenrod for `c⁻¹ g'`,
`contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq`); `F` is smooth near `ψ p`
(P2-2a). Naturality: `Ric_g(dΦ v, dΦ w) = Ric_{c⁻¹g'}(v, w)`
(the partial-diffeomorphism naturality used for `metricScalarAt` in
`box218ScaledLocalIsometryScalar`, at the level of `ricciTensor`), and
`∇²_g F(dΦ v, dΦ w) = ∇²_{c⁻¹g'}(F ∘ Φ)(v, w)` (`hessFun_comp_of_local_isometry_on`, after replacing
`F` by a global smooth function with the same germ); scale invariance `ricciTensor_scaleMetric`,
`hessFun_scaleMetric`; `F ∘ Φ = h` near `p`; so the sum is `(c⁻¹/2) g'(v, w) = (1/2) g(dΦ v, dΦ w)`,
and `dΦ_p` is onto.
*Model:* `ψ = c^{-1/2} ·` on `ℝⁿ`, `h = |x|²/(4c)`, `F = |y|²/4`. `n = 1`: `F'' = 1/2`.
*Size:* 120–250 lines. -/
def Box218ScaledLocalIsometrySolitonIdentityStatement : Prop :=
  ∀ {m n : ℕ} [NeZero n] {C : Type u} {R : Type v} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) C] [IsManifold (𝓡 m) ∞ C] [T2Space C]
    [SigmaCompactSpace C] [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin n)) R]
    [IsManifold (𝓡 n) ∞ R] [T2Space R] [SigmaCompactSpace R]
    (g' : SmoothRiemannianMetric (𝓡 m) C) (g : SmoothRiemannianMetric (𝓡 n) R) (c : ℝ)
    (_hc : 0 < c) (ψ : C → R), m = n →
    (∀ q, ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g' a b = ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g (ψ a) (ψ b)) →
    ∀ (h : C → ℝ) (F : R → ℝ), ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ h → (∀ q, F (ψ q) = h q) →
    (∀ (q : C) (v w : TangentSpace (𝓡 m) q),
      ricciTensor g' q v w + hessFun g' h q v w = (c⁻¹ / 2) * g'.inner q v w) →
    ∀ (p : C) (v w : TangentSpace (𝓡 n) (ψ p)),
      ricciTensor g (ψ p) v w + hessFun g F (ψ p) v w = (1 / 2) * g.inner (ψ p) v w

/-! ## Proved child (P2-2a) and (P2-2) over (P2-2b) -/

/-- **(P2-2a)** A function whose pull-back by a scaled local isometry is smooth is smooth on the
image. -/
theorem box218ScaledLocalIsometrySmooth : Box218ScaledLocalIsometrySmoothStatement.{u, v} := by
  intro m n _ C R _ _ _ _ _ _ _ _ _ _ g' g c hc ψ hmn hloc h F hh hFψ p
  subst hmn
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne m⟩
  let g'' := scaleMetric c⁻¹ (inv_pos.mpr hc) g'
  have hsq : ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (inv_pos.mpr hc).le,
      inv_mul_cancel₀ hc.ne', Real.sqrt_one, ENNReal.ofReal_one]
  have hloc' : ∀ x ∈ (univ : Set C), ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W,
      riemannianEDistOf g (ψ a) (ψ b) = riemannianEDistOf g'' a b := fun x _ => by
    obtain ⟨U, hU, hd⟩ := hloc x
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    rw [edistOf_scale, hd a ha b hb, ← mul_assoc, hsq, one_mul]
  have hdiff := isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq g'' g rfl isOpen_univ hloc'
  have hf : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ ψ p := hdiff ⟨p, mem_univ p⟩
  have hev : F =ᶠ[𝓝 (ψ p)] h ∘ hf.localInverse := by
    filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id] at hy ⊢
    rw [← hFψ, hy]
  exact ((hh _).comp (ψ p) hf.contMDiffAt_localInverse).congr_of_eventuallyEq hev

/-- **(P2-2)** over the identity child (P2-2b); smoothness is (P2-2a). -/
theorem box218ScaledLocalIsometrySoliton_of_identity
    (hid : Box218ScaledLocalIsometrySolitonIdentityStatement.{u, v}) :
    Box218ScaledLocalIsometrySolitonStatement.{u, v} := by
  intro m n _ C R _ _ _ _ _ _ _ _ _ _ g' g c hc ψ hmn hloc h F hh hFψ hsol p
  exact ⟨box218ScaledLocalIsometrySmooth g' g c hc ψ hmn hloc h F hh hFψ p,
    hid g' g c hc ψ hmn hloc h F hh hFψ hsol p⟩

/-! ## The glue -/

/-- **`Box218ShrinkerPotentialStatement`** (R2) over the flow-side soliton identity (P2-1) and
the generic scaled transfer (P2-2). -/
theorem box218ShrinkerPotential_of_children (hflow : Box218FlowSolitonPotentialStatement)
    (htr : Box218ScaledLocalIsometrySolitonStatement.{0, 0}) :
    Box218ShrinkerPotentialStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet
  obtain ⟨f, hf⟩ := hflow L W hW
  obtain ⟨t₀, ht₀⟩ := L.nontrivial.nonempty
  set T : L.limit.times := ⟨t₀, ht₀⟩ with hT
  set F : reg.R → ℝ := fun a => f ⟨T, Sm.phiInv T (reg.ι a)⟩ with hF
  have key : ∀ a : reg.R, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ F a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        ricciTensor reg.g a v w + hessFun reg.g F a v w = (1 / 2) * reg.g.inner a v w := by
    intro a
    obtain ⟨φ, hφ, s, hs, p, hp⟩ := box218RegularChartThrough L hI X Sm reg hiff a T
    obtain ⟨ψ, hψι, hψloc⟩ := hmet φ hφ s
    have hdn : φ.dim = n := box218RegularChartDim L hI X Sm reg φ hφ s ψ hψι hψloc ⟨p⟩
    have hψp : ψ p = a := reg.singular.isOpenEmbedding.injective ((hψι p).trans hp)
    have hsneg : (s : ℝ) < 0 := ((Set.ext_iff.mp L.times_eq _).mp (φ.times_subset s.2)).1
    have hc : 0 < |(s : ℝ)| := abs_pos.mpr hsneg.ne
    have hFψ : ∀ q, F (ψ q) = f (φ (q, s)).val := by
      intro q
      have htime : (φ (q, s)).val.time = T := Subtype.ext ((φ.time_apply (q, s)).trans hs)
      simp only [hF]
      rw [hψι q]
      generalize (φ (q, s)).val = z at htime ⊢
      obtain ⟨zt, zp⟩ := z
      subst htime
      rw [Sm.phiInv_phi]
    obtain ⟨hsm, hsol⟩ := hf φ hφ s
    have h := htr (φ.metric s) reg.g |(s : ℝ)| hc ψ hdn hψloc _ F hsm hFψ hsol p
    rw [hψp] at h
    exact h
  exact ⟨⟨F, fun a => (key a).1⟩, fun a v w => (key a).2 v w⟩

/-- **`Box218ShrinkerPotentialStatement`** (R2) over the open children (P2-1) (flow-side
(2.19)) and (P2-2b) (generic transported identity); (P2-2a) is proved. -/
theorem box218ShrinkerPotential_of_openChildren (hflow : Box218FlowSolitonPotentialStatement)
    (hid : Box218ScaledLocalIsometrySolitonIdentityStatement.{0, 0}) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_children hflow (box218ScaledLocalIsometrySoliton_of_identity hid)

end RicciFlow.Bamler.Structure
