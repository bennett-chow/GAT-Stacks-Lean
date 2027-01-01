/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeDilationSplit
import RicciFlow.Bamler.Structure.HomothetyFlowDomainSmoothSplit

/-! # Box 2.18, (Dil-1) `Box218ContractingFlowHomothetyStatement`, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770
(`∇²f = g/2`, l.767). The target is (Dil-1) (`Box218ConeDilationSplit.lean`). Write
`W = -2∇f` (`coneRadialHomothetyField`), `D_τ` (`homothetyFlowDomain`), `Φ_τ`
(`homothetyFlowMap`), `J(a)` for the maximal interval of the integral curve of `W` through `a`,
`G₀ = {a : ∀ τ ≥ 0, a ∈ D_τ}` (so `[0, ∞) ⊆ J(a)`), `G = ι G₀` and `Φ^X_τ`
(`box218ContractingFlowX`) for the flow transported to `X`.

* (Dh-1, PROVED here) the formal clauses: `Φ^X_τ (ι a) = ι (Φ_τ a)`
  (`box218ContractingFlowX_apply`, `ι` injective), `Φ_τ` maps `G₀` to `G₀` and
  `Φ_τ Φ_σ = Φ_{τ+σ}` on `G₀` (`homothetyFlowMap_mem_forward`, `homothetyFlowMap_forward_add`:
  `Φ_τ` is the maximal flow on `D_τ` (J514) and `TauCeti.maximalIntegralCurve_add`), `Φ_0 = id`
  (`homothetyFlowMap_zero`).
* (Dh-2, child) `Box218ContractingFlowHomothetyLeStatement`: `d(Φ_τ x, Φ_τ y) ≤ e^{-τ} d(x, y)`
  on `G`.
* (Dh-3, child) `Box218ContractingFlowHomothetyGeStatement`: `d(Φ_τ x, Φ_τ y) ≥ e^{-τ} d(x, y)`
  on `G`.
* (Dh-4) `Box218ContractingFlowRayStatement`: the ray identity on `G` (no (Hv-2)); PROVED here
  (`box218ContractingFlowRay_of_children`) over
  (Dh-4a) `Box218ContractingFlowRadialScalingStatement` `d(x₀, Φ_t x) = e^{-t} d(x₀, x)` and
  (Dh-4b) `Box218ContractingFlowRaySegmentStatement`
  `d(Φ_τ x, Φ_σ x) ≤ |e^{-τ} - e^{-σ}| d(x₀, x)`; `≥` is the triangle inequality through `x₀`.
* (Glue, PROVED here: `box218ContractingFlowHomothety_of_children`,
  `box218ContractingFlowHomothety_of_openChildren`).

*Truth check on `X = ℝⁿ/Γ`* (`Γ ⊂ O(n)` finite, `f = c + |x|²/4`, `x₀ = 0`): `W = -x`,
`Φ_τ x = e^{-τ} x`, `G = ℛ_X` (the singular set is a union of cones over `0`, invariant under
scaling). The quotient distance `d([x], [y]) = min_γ |x - γ y|` scales by `e^{-τ}`, so (Dh-2) and
(Dh-3) hold with equality; `d([e^{-τ} x], [e^{-σ} x]) = min_γ |e^{-τ} x - e^{-σ} γ x|`
`≥ |e^{-τ} - e^{-σ}| |x|`, with equality at `γ = 1`, so (Dh-4) holds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## (Dh-1) The formal clauses -/

section Formal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- `D_τ = {a : τ ∈ J(a)}` pointwise, for `τ ≥ 0`. -/
theorem mem_homothetyFlowDomain_iff (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ) {a : M} :
    a ∈ homothetyFlowDomain g f τ ↔
      τ ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) a := by
  rw [homothetyFlowDomain_eq_preimage g f hτ]
  rfl

/-- **(Dh-1a) The forward-complete set is flow invariant.** If the `W`-flow line from `a` exists
for all forward times, so does the one from `Φ_σ a`, `σ ≥ 0`. -/
theorem homothetyFlowMap_mem_forward (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {σ : ℝ} (hσ : 0 ≤ σ) {a : M}
    (ha : ∀ τ : ℝ, 0 ≤ τ → a ∈ homothetyFlowDomain g f τ) (τ : ℝ) (hτ : 0 ≤ τ) :
    homothetyFlowMap g f σ a ∈ homothetyFlowDomain g f τ := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have haσ := (mem_homothetyFlowDomain_iff g f hσ).1 (ha σ hσ)
  rw [homothetyFlowMap_eq_maximalIntegralCurve g f hσ (ha σ hσ),
    mem_homothetyFlowDomain_iff g f hτ,
    TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hv haσ]
  exact (mem_homothetyFlowDomain_iff g f (add_nonneg hσ hτ)).1 (ha _ (add_nonneg hσ hτ))

/-- **(Dh-1b) The semigroup law on the forward-complete set.** -/
theorem homothetyFlowMap_forward_add (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) {a : M}
    (ha : ∀ τ : ℝ, 0 ≤ τ → a ∈ homothetyFlowDomain g f τ) :
    homothetyFlowMap g f τ (homothetyFlowMap g f σ a) = homothetyFlowMap g f (τ + σ) a := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have haσ := (mem_homothetyFlowDomain_iff g f hσ).1 (ha σ hσ)
  have haστ := (mem_homothetyFlowDomain_iff g f (add_nonneg hσ hτ)).1
    (ha _ (add_nonneg hσ hτ))
  rw [homothetyFlowMap_eq_maximalIntegralCurve g f hτ (homothetyFlowMap_mem_forward g f hσ ha τ hτ),
    homothetyFlowMap_eq_maximalIntegralCurve g f hσ (ha σ hσ),
    homothetyFlowMap_eq_maximalIntegralCurve g f (add_nonneg hτ hσ) (ha _ (add_nonneg hτ hσ)),
    add_comm τ σ]
  exact (TauCeti.maximalIntegralCurve_add hv haσ haστ).symm

end Formal

open scoped NNReal ENNReal

/-- `Φ^X_τ (ι a) = ι (Φ_τ a)` (`ι` injective). -/
theorem box218ContractingFlowX_apply {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (τ : ℝ) (a : reg.R) :
    box218ContractingFlowX reg f τ (reg.ι a) = reg.ι (homothetyFlowMap reg.g f τ a) := by
  have hinj : Function.Injective reg.ι := reg.singular.isOpenEmbedding.injective
  have h : reg.ι a ∈ range reg.ι := mem_range_self a
  unfold box218ContractingFlowX
  rw [dite_eq_left h]
  congr 2
  exact hinj h.choose_spec

/-- **(Dh-1) The formal clauses of `IsContractingSemigroupOn`** for `G = ι G₀` and `Φ^X`:
`Φ^X_τ` maps `G` to `G`, `Φ^X_0 = id` on `G`, and `Φ^X_τ Φ^X_σ = Φ^X_{τ+σ}` on `G`. -/
theorem box218ContractingFlow_formal {n : ℕ} {X : Type} [MetricSpace X]
    (reg : SingularSpaceData n X) (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) :
    (∀ τ : ℝ, 0 ≤ τ → MapsTo (box218ContractingFlowX reg f τ) (box218ContractingGood reg f)
      (box218ContractingGood reg f)) ∧
    (∀ x ∈ box218ContractingGood reg f, box218ContractingFlowX reg f 0 x = x) ∧
    ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x ∈ box218ContractingGood reg f,
      box218ContractingFlowX reg f τ (box218ContractingFlowX reg f σ x) =
        box218ContractingFlowX reg f (τ + σ) x := by
  refine ⟨fun τ hτ => ?_, fun x hx => ?_, fun τ σ hτ hσ x hx => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [box218ContractingFlowX_apply]
    exact ⟨_, homothetyFlowMap_mem_forward reg.g f hτ ha, rfl⟩
  · obtain ⟨a, -, rfl⟩ := hx
    rw [box218ContractingFlowX_apply, homothetyFlowMap_zero]
    rfl
  · obtain ⟨a, ha, rfl⟩ := hx
    rw [box218ContractingFlowX_apply, box218ContractingFlowX_apply,
      box218ContractingFlowX_apply, homothetyFlowMap_forward_add reg.g f hτ hσ ha]

/-! ## Children -/

/-- **Child (Dh-2): the contracting flow does not increase `d` beyond the factor `e^{-τ}`.**
Hypotheses of (Dil-1): for `x, y ∈ G` and `τ ≥ 0`, `d(Φ_τ x, Φ_τ y) ≤ e^{-τ} d(x, y)`.
*Why true:* (Hv-2) gives `Φ_τ^* g = e^{-2τ} g` on the open `D_τ`, so `Φ_τ` multiplies the
`g`-length of every `C¹` curve in `D_τ` by `e^{-τ}` (J521 `riemannianConformalLocalLipschitz'`,
J524 `homothetyFlowCurveLipschitz_of_conformal`), and `d = d_g` locally on `ℛ_X` (clause 3).
`d(x, y)` is the infimum of `g`-lengths of curves in `ℛ_X` from `x` to `y` (J511
`regularNearShortestCurve`; `𝒮_X` has codimension `≥ 4`). THE GAP: such a curve may leave
`D_τ` (its points may flow into `𝒮_X` before time `τ`). Its complement `ℛ_X ∖ D_τ` is the
inward `τ`-shadow of `𝒮_X`; by the volume scaling (Dn-2a) and `dim_𝓜 𝒮_X ≤ n - 4` it has
Minkowski codimension `≥ 3` in a tube, so a near-shortest curve can be perturbed (in a tube of
nearby parallel curves, a Fubini argument) to a curve in `D_τ` of almost the same length.
*Model:* `ℝⁿ/Γ`: equality. *Size:* 300–450 lines; split next into (Dh-2a) length scaling of
`C¹` curves in `D_τ` (from J524) and (Dh-2b) near-shortest curves between points of `G` in
`D_τ` (the perturbation, with the shadow estimate). -/
def Box218ContractingFlowHomothetyLeStatement : Prop :=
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
      ∀ τ : ℝ, 0 ≤ τ → ∀ x ∈ box218ContractingGood reg f, ∀ y ∈ box218ContractingGood reg f,
        dist (box218ContractingFlowX reg f τ x) (box218ContractingFlowX reg f τ y) ≤
          Real.exp (-τ) * dist x y

/-- **Child (Dh-3): the contracting flow does not decrease `d` beyond the factor `e^{-τ}`.**
Hypotheses of (Dil-1): for `x, y ∈ G` and `τ ≥ 0`, `e^{-τ} d(x, y) ≤ d(Φ_τ x, Φ_τ y)`.
*Why true:* the expanding flow `Ψ_τ` (time `-τ` maximal flow of `W`) is defined at `Φ_τ a`
for `a ∈ G₀` (`-τ ∈ J(Φ_τ a)` iff `0 ∈ J(a)`, `TauCeti` flow law) with `Ψ_τ Φ_τ a = a`, and
`Ψ_τ^* g = e^{2τ} g` on its open domain (the (Hv-2) computation for negative time). As in (Dh-2),
near-shortest curves from `Φ_τ x` to `Φ_τ y` can be taken in the domain of `Ψ_τ` (its
complement is the outward `τ`-shadow of `𝒮_X`, again of codimension `≥ 3`), and `Ψ_τ`
multiplies their lengths by `e^{τ}`, so `d(x, y) ≤ e^{τ} d(Φ_τ x, Φ_τ y)`.
*Model:* `ℝⁿ/Γ`: equality. *Size:* 300–450 lines; shares (Dh-2b) with the time reversed, plus a
negative-time sibling of (Hv-2) (the (Cf-2)/(Jc-L) route works for `σ ≤ 0` unchanged). -/
def Box218ContractingFlowHomothetyGeStatement : Prop :=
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
      ∀ τ : ℝ, 0 ≤ τ → ∀ x ∈ box218ContractingGood reg f, ∀ y ∈ box218ContractingGood reg f,
        Real.exp (-τ) * dist x y ≤
          dist (box218ContractingFlowX reg f τ x) (box218ContractingFlowX reg f τ y)

/-- **Child (Dh-4): the ray identity.** Hypotheses of (Dil-1) without (Hv-2): for `x ∈ G` and
`τ, σ ≥ 0`, `d(Φ_τ x, Φ_σ x) = |e^{-τ} - e^{-σ}| d(x₀, x)`.
*Why true:* write `r = d(x₀, ·)`, so `f = c + r²/4` on `ℛ_X`. Along the flow line `γ` from
`a ∈ G₀`, `F = f - c` satisfies `F(γ(t)) = e^{-2t} F(a)` (J477, `ConeRadialFlowDisplacementProof`,
from `|∇f|² = f - c`), so `r(Φ_t x) = e^{-t} r(x)`. The speed is `|W| = 2|∇f| = 2√(f - c) = r`,
so for `σ ≤ τ` the curve `γ|[σ, τ]` has length `∫_σ^τ e^{-t} r(x) dt = (e^{-σ} - e^{-τ}) r(x)`
and lies in `ℛ_X`; with `d|_{ℛ_X} ≤ d_g`-length (clause 3, chained along the curve) this gives
`≤`. The reverse inequality is the triangle inequality through `x₀`:
`r(Φ_σ x) ≤ r(Φ_τ x) + d(Φ_τ x, Φ_σ x)`.
*Model:* `ℝⁿ/Γ`: shown in the module docstring. *Size:* 150–250 lines (length of a `C¹` curve
bounds `d` via clause 3 and a Lebesgue chain, J524 `le_of_locally_additive_chain`). -/
def Box218ContractingFlowRayStatement : Prop :=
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
      ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x ∈ box218ContractingGood reg f,
        dist (box218ContractingFlowX reg f τ x) (box218ContractingFlowX reg f σ x) =
          |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x

/-- **Sub-child (Dh-4a): radial scaling.** Hypotheses of (Dil-1) without (Hv-2): for `x ∈ G`
and `t ≥ 0`, `d(x₀, Φ_t x) = e^{-t} d(x₀, x)`.
*Why true:* `∇²f = g/2` gives `d(|∇f|² - f) = 2∇²f(∇f, ·) - df = 0`, and `f - c = r²/4` with `r`
`1`-Lipschitz for `d = d_g` locally (clause 3) gives `|∇f|² = f - c` (the (R5) identity, to be
re-derived here, not assumed). Then `F = f - c` satisfies `(F ∘ γ)' = -2|∇f|² = -2 F ∘ γ` along a
flow line `γ` of `W = -2∇f`, so `F(γ t) = e^{-2t} F(γ 0)` (the ODE of J477), i.e.
`r(Φ_t x)² = e^{-2t} r(x)²`.
*Model:* `ℝⁿ/Γ`: `|e^{-t} x| = e^{-t} |x|`. *Size:* 100–160 lines. -/
def Box218ContractingFlowRadialScalingStatement : Prop :=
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
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ box218ContractingGood reg f,
        dist x₀ (box218ContractingFlowX reg f t x) = Real.exp (-t) * dist x₀ x

/-- **Sub-child (Dh-4b): the flow segment is short.** Hypotheses of (Dil-1) without (Hv-2): for
`x ∈ G` and `τ, σ ≥ 0`, `d(Φ_τ x, Φ_σ x) ≤ |e^{-τ} - e^{-σ}| d(x₀, x)`.
*Why true:* the speed of the flow line is `|W| = 2|∇f| = r = e^{-t} r(x)` (Dh-4a), so for
`σ ≤ τ` the segment `γ|[σ, τ]` in `ℛ_X` has `g`-length `(e^{-σ} - e^{-τ}) r(x)`, and `d` is at
most the `g`-length of a curve in `ℛ_X` (clause 3 locally, chained along the compact segment;
J524 `le_of_locally_additive_chain`, J477 `riemannianEDistOf_le_intervalIntegral_speed_Ioo`).
*Model:* `ℝⁿ/Γ`: equality. *Size:* 120–200 lines. -/
def Box218ContractingFlowRaySegmentStatement : Prop :=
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
      ∀ τ σ : ℝ, 0 ≤ τ → 0 ≤ σ → ∀ x ∈ box218ContractingGood reg f,
        dist (box218ContractingFlowX reg f τ x) (box218ContractingFlowX reg f σ x) ≤
          |Real.exp (-τ) - Real.exp (-σ)| * dist x₀ x

/-- **(Dh-4) from (Dh-4a) and (Dh-4b)**: the lower bound is the triangle inequality through
`x₀`, `|r(Φ_τ x) - r(Φ_σ x)| ≤ d(Φ_τ x, Φ_σ x)`, with (Dh-4a). -/
theorem box218ContractingFlowRay_of_children (hrad : Box218ContractingFlowRadialScalingStatement)
    (hseg : Box218ContractingFlowRaySegmentStatement) : Box218ContractingFlowRayStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet f x₀ c hhess hfc hm τ σ hτ hσ x hx
  refine le_antisymm (hseg L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm τ σ hτ hσ x hx) ?_
  have h := abs_dist_sub_le (box218ContractingFlowX reg f τ x)
    (box218ContractingFlowX reg f σ x) x₀
  have h1 := hrad L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm τ hτ x hx
  have h2 := hrad L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm σ hσ x hx
  rw [dist_comm _ x₀, dist_comm _ x₀, h1, h2, ← sub_mul, abs_mul,
    abs_of_nonneg (dist_nonneg (x := x₀) (y := x))] at h
  exact h

/-! ## Glue -/

/-- **(Dil-1) from its children**: (Dh-1) proved here, (Dh-2), (Dh-3), (Dh-4). -/
theorem box218ContractingFlowHomothety_of_children
    (hle : Box218ContractingFlowHomothetyLeStatement)
    (hge : Box218ContractingFlowHomothetyGeStatement)
    (hray : Box218ContractingFlowRayStatement) :
    Box218ContractingFlowHomothetyStatement := by
  intro hconf n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet f x₀ c hhess hfc hm
  obtain ⟨hmaps, hzero, hadd⟩ := box218ContractingFlow_formal reg f
  refine ⟨hmaps, hzero, hadd, fun τ hτ x hx y hy => le_antisymm ?_ ?_,
    hray L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm⟩
  · exact hle hconf L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm τ hτ x hx y hy
  · exact hge hconf L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc hm τ hτ x hx y hy

/-- **(Dil-1) over its open leaves** (Dh-2), (Dh-3), (Dh-4a), (Dh-4b); (Dh-1) and the
(Dh-4) glue proved. -/
theorem box218ContractingFlowHomothety_of_openChildren
    (hle : Box218ContractingFlowHomothetyLeStatement)
    (hge : Box218ContractingFlowHomothetyGeStatement)
    (hrad : Box218ContractingFlowRadialScalingStatement)
    (hseg : Box218ContractingFlowRaySegmentStatement) :
    Box218ContractingFlowHomothetyStatement :=
  box218ContractingFlowHomothety_of_children hle hge
    (box218ContractingFlowRay_of_children hrad hseg)

end RicciFlow.Bamler.Structure
