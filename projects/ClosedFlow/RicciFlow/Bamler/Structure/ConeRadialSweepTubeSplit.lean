/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialSweepAvoidanceSplit

/-! # Box 2.18, (Sw-1): the tube of near-shortest curves, split over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (route J457); clause 3
of Definition 2.15 (l.690–700). The target is (Sw-1) `ConeRadialSweepTubeStatement`
(`ConeRadialSweepAvoidanceSplit.lean`, frozen).

The Minkowski bound and `d < n - 2` in (Sw-1) are not used: the tube exists on every singular
space. The split separates the choice of the base curve (clause 3) from the generic
construction of a non-degenerate family around it.

* (Tu-base, PROVED here) `regularNearShortestCurve`: clause 3 gives a `C¹` curve in `ℛ_X` from
  `a` to `b` whose variation in `X` is at most `d(a, b) + ε` (variation `≤` `g`-length).
* (Tu-tube, child) `RegularCurveTubeStatement`: around a continuous curve `γ` in `ℛ_X` of
  variation `≤ ℓ`, a non-degenerate family `σ_v` with endpoints `η`-close to those of `γ`,
  variation `≤ ℓ + η`, uniformly Lipschitz, in a compact `Q ⊆ ℛ_X`, with the tube bound.
* (Glue, PROVED here) `coneRadialSweepTube_of_children`, with `ε / 4` for both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric Manifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **(Tu-base): a near-shortest regular curve.** For `a, b ∈ ℛ_X` and `ε > 0` there is a curve
`γ : [0, 1] → ℛ_X`, continuous, from `a` to `b`, with `Var(ι ∘ γ) ≤ d(a, b) + ε`.
*Source:* clause 3 of Definition 2.15 (l.690–700): `d = d_g` on `ℛ_X`.
Proved below (`regularNearShortestCurve`). -/
def RegularNearShortestCurveStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (a b : reg.R) (ε : ℝ),
    0 < ε → ∃ γ : ℝ → reg.R, γ 0 = a ∧ γ 1 = b ∧ ContinuousOn γ (Icc 0 1) ∧
      eVariationOn (reg.ι ∘ γ) (Icc 0 1) ≤ ENNReal.ofReal (dist (reg.ι a) (reg.ι b) + ε)

/-- **Child (Tu-tube): a non-degenerate tube around a curve in `ℛ_X`.** Let `γ : [0, 1] → ℛ_X` be
continuous with `Var(ι ∘ γ) ≤ ℓ`, and `η > 0`. There are `B ⊂ ℝⁿ` with `vol B > 0`, a compact
`Q ⊆ ℛ_X`, `L ≥ 0`, `C < ∞` and curves `σ_v : [0, 1] → Q` (`v ∈ B`), continuous, with
`d(γ 0, σ_v 0), d(γ 1, σ_v 1) < η`, `Var(ι ∘ σ_v) ≤ ℓ + η`, `L`-Lipschitz into `X`, and
`vol{v ∈ B : σ_v(s) ∈ A} ≤ C vol_g A` for every `s ∈ [0, 1]` and every `A ⊆ ℛ_X`.
*Source:* behind l.770 (route J457); clause 3 of Definition 2.15 (`d = d_g` on `ℛ_X`).
*Why true:* (Tu-1) `γ([0, 1])` is compact in `ℛ_X`; cover it by finitely many chart balls on
which the chart is bi-Lipschitz for `g` with constant `1 + δ` against the constant metric `g(p)`,
and take a Lebesgue number. (Tu-2) A fine partition `0 = s₀ < … < s_N = 1` and the chart segments
between consecutive `γ(sₖ)` give a piecewise `C¹` polygon `γ'` with `g`-length
`≤ (1 + δ)² Var(ι ∘ γ) ≤ ℓ + η/2`, using `d_g(p, q) ≥ (1 + δ)⁻¹ |φ p - φ q|_{g(p)}` for close
`p, q` (short curves stay in the chart). (Tu-3) In chart `k`, `σ_v(s) = φₖ⁻¹(φₖ(γ' s) + v)` for
`|v| < η'`: the map `v ↦ σ_v(s)` is a translation in the chart, and `vol_g = ρ dx` with
`ρ ≥ c > 0` on the compact chart pieces (`riemannianVolumeMeasure` in a chart, J479), so the tube
bound holds with `C = 1/c` (pass to a measurable hull of `A`). (Tu-4) Chart transitions: replace
chart `k + 1` by `Aₖ ∘ φₖ₊₁`, `Aₖ = D(φₖ ∘ φₖ₊₁⁻¹)`, at the junction point `p = γ'(sₖ₊₁)`, so the
transition `ψ` of the `v`-parametrisations has `Dψ(0) = I`; in a short window after `sₖ₊₁`, move
linearly in chart `k + 1` from `p + ψ(v)` to `p + v`. The map `v ↦ (1 - t)ψ(v) + t v` has
derivative `I + O(|v|)`, hence is injective with Jacobian `≥ 1/2` for `|v| < η'` small, and the
window adds length `O(|v|)`. Then `Var(ι ∘ σ_v) ≤` `g`-length `≤ ℓ + η` for `η'` small,
the endpoints move by `O(η')`, the speed is bounded, and `Q` is the image of the compact
`B̄(0, η'/2) × [0, 1]`. (`n = 0`: `γ` is constant, `σ_v = γ`, and the point has positive
`vol_g` by clause 4.)
*Size:* 350–450 lines; split next into (Tu-1)–(Tu-4). -/
def RegularCurveTubeStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (γ : ℝ → reg.R) (ℓ η : ℝ),
    ContinuousOn γ (Icc 0 1) → eVariationOn (reg.ι ∘ γ) (Icc 0 1) ≤ ENNReal.ofReal ℓ → 0 < η →
    ∃ (σ : EuclideanSpace ℝ (Fin n) → ℝ → reg.R) (B : Set (EuclideanSpace ℝ (Fin n)))
      (Q : Set reg.R) (L : ℝ) (C : ℝ≥0∞),
      volume B ≠ 0 ∧ IsCompact Q ∧ 0 ≤ L ∧ C ≠ ⊤ ∧
      (∀ v ∈ B, ContinuousOn (σ v) (Icc 0 1) ∧
        dist (reg.ι (γ 0)) (reg.ι (σ v 0)) < η ∧ dist (reg.ι (γ 1)) (reg.ι (σ v 1)) < η ∧
        eVariationOn (reg.ι ∘ σ v) (Icc 0 1) ≤ ENNReal.ofReal (ℓ + η)) ∧
      (∀ v ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, σ v s ∈ Q) ∧
      (∀ v ∈ B, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        dist (reg.ι (σ v s₁)) (reg.ι (σ v s₂)) ≤ L * |s₁ - s₂|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ A : Set reg.R,
        volume {v | v ∈ B ∧ σ v s ∈ A} ≤ C * riemannianVolumeMeasure (𝓡 n) reg.R reg.g A)

/-! ## (Tu-base) -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- **(Tu-base) proved.** Clause 3 (`d = d_g` on `ℛ_X`) gives a `C¹` curve of `g`-length
`< d(a, b) + ε`; every partition sum of `ι ∘ γ` is at most the `g`-length (each term is a
Riemannian distance, bounded by the length of the arc, and lengths add). -/
theorem regularNearShortestCurve : RegularNearShortestCurveStatement := by
  intro n X _ reg a b ε hε
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : reg.R → Type _) :=
    ⟨reg.g.toRiemannianMetric⟩
  have hd : ∀ x y : reg.R, edist (reg.ι x) (reg.ι y) = riemannianEDist (𝓡 n) x y :=
    fun x y => reg.singular.edist_eq x y
  have hlt : riemannianEDist (𝓡 n) a b < ENNReal.ofReal (dist (reg.ι a) (reg.ι b) + ε) := by
    rw [← hd, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓡 n) hlt
  refine ⟨γ, hγ0, hγ1, hγ.continuousOn, le_trans ?_ hlen.le⟩
  unfold eVariationOn
  refine iSup_le ?_
  rintro ⟨N, u, hu, hus⟩
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, edist ((reg.ι ∘ γ) (u (i + 1))) ((reg.ι ∘ γ) (u i))
      ≤ pathELength (𝓡 n) γ (u 0) (u m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,
        ← pathELength_add (I := 𝓡 n) (γ := γ) (hu (Nat.zero_le m)) (hu (Nat.le_succ m))]
      refine add_le_add ih ?_
      rw [edist_comm, Function.comp_apply, Function.comp_apply, hd]
      exact riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc (hus m).1 (hus (m + 1)).2)) rfl rfl (hu (Nat.le_succ m))
  exact (key N).trans (pathELength_mono (hus 0).1 (hus N).2)

/-! ## Glue -/

/-- **(Sw-1) from (Tu-base) and (Tu-tube).** Take the base curve with `ε / 4` and the tube with
`ℓ = d(a, b) + ε / 4`, `η = ε / 4`; the triangle inequality
`d(a, b) < d(σ_v 0, σ_v 1) + ε / 2` turns the variation bound into near-minimality. -/
theorem coneRadialSweepTube_of_children (hbase : RegularNearShortestCurveStatement)
    (htube : RegularCurveTubeStatement) : ConeRadialSweepTubeStatement := by
  intro n X _ _ reg d _ _ a b ε hε
  obtain ⟨γ, hγ0, hγ1, hγc, hγv⟩ := hbase reg a b (ε / 4) (by positivity)
  obtain ⟨σ, B, Q, L, C, hB, hQ, hL, hC, hσ, hσQ, hσL, hσvol⟩ :=
    htube reg γ (dist (reg.ι a) (reg.ι b) + ε / 4) (ε / 4) hγc hγv (by positivity)
  refine ⟨σ, B, Q, L, C, hB, hQ, hL, hC, fun v hv => ?_, hσQ, hσL, hσvol⟩
  obtain ⟨hc, h0, h1, hvar⟩ := hσ v hv
  rw [hγ0] at h0
  rw [hγ1] at h1
  refine ⟨hc, by linarith, by linarith, hvar.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have htri := dist_triangle4 (reg.ι a) (reg.ι (σ v 0)) (reg.ι (σ v 1)) (reg.ι b)
  rw [dist_comm (reg.ι (σ v 1)) (reg.ι b)] at htri
  linarith

/-- **(Sw-1) over (Tu-tube) alone.** -/
theorem coneRadialSweepTube_of_tube (htube : RegularCurveTubeStatement) :
    ConeRadialSweepTubeStatement :=
  coneRadialSweepTube_of_children regularNearShortestCurve htube

end RicciFlow.Bamler.Structure
