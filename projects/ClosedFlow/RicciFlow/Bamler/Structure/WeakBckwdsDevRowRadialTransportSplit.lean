/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRadialBandInvariantProof
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSliceChildren

/-! # b2-i (row transport of the radial band) over two row-level children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753) and
l.5826–5829 (`∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`), at the row level. Source note:
the project notes
`the project notes`, §2a.

`weakBckwdsDevRowRadialTransport_of_children` proves the frozen
`WeakBckwdsDevRowRadialTransportStatement` (b2-i, `WeakBckwdsDevRadialBandInvariantProof.lean`)
over two children.

* **(A0) continuity** `WeakBckwdsDevRowRadialContinuityStatement`: along a static row worldline,
  the radial value `qⱼ` and `|yⱼ|² = Σ yⱼ,ₖ²` are continuous in the slab time on `[-3, t₂]`.
* **(A1) pointwise drift** `WeakBckwdsDevRowRadialDriftStatement`: at row points of the band
  `qⱼ ≥ q₁ > 0`, `fⱼ ≤ G₁` with slab time in `[-3, t₂]`, `qⱼ` and `|yⱼ|²` have time derivatives of
  size `≤ η`, eventually in `j`, for every `η > 0`. This is where the weighted `L²` bounds of the
  rows are upgraded to pointwise bounds, through the row floor of b1 (i).

The rest is real analysis, proved here.

* `abs_sub_le_of_drift_forward` / `abs_sub_le_of_drift`: a continuity (first-exit) argument. Two
  continuous functions whose derivatives are `≤ η` while they stay within `B` of their initial
  values move by at most `2η|σ - s|`, if `2η|σ - s| ≤ B`.
* `radialBand_transport_real`: with `q + |y|² = 4τ(f - W)`, `-Y ≤ W ≤ 0`
  (`limitRowNashNonpos`, `LimitRow.entropy`), the starting bound `q + |y|² ≤ 10(|G| + |Y|)` at
  `τ ≤ 5/2`, and `η = min(q₀/24, 1/12)`, the radial value stays `≥ 3q₀/4` and
  `f ≤ (10(|G| + |Y|) + 1)/(4m)`, `m = min(-t₂, 1/2)`, on `[s - 1/2, t₂]`.

*Refute verdict on b2-i.* Not refuted. The rows are genuine Ricci flows with genuine heat
kernels, and `yⱼ` solve the heat equation pointwise (`WeakBckwdsRowHyps.heat`), so there is no
junk value to exploit. A sparse curvature bubble of scale `δ` at a band point has weighted
`L²` cost `≈ δ^{n-2} → 0`, so the integral hypotheses alone do not exclude it; it is excluded
pointwise by the row floor of b1 (i) (Prop_extending plus `epsRegCodimTwoDomain`, an
`ε`-regularity theorem, which is pointwise). Even such a bubble moves `q`, `|y|²` and `f` at a
fixed manifold point only by `O(δ)` (distances change by `∫ Ric ≈ δ⁻²·δ·δ²`). Child (A1) is
where that floor enters; it is applied only at points that are currently in the band, so there
is no circularity with b1 (ii), survival, or the endpoint floor.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Real analysis: the first-exit argument -/

/-- A derivative of size `≤ η` gives a one-sided local bound `|g v - g u| ≤ 2η(v - u)`. -/
theorem eventually_abs_sub_le_of_hasDerivAt {g : ℝ → ℝ} {d η u : ℝ} (hd : HasDerivAt g d u)
    (hdη : |d| ≤ η) (hη : 0 < η) : ∀ᶠ v in 𝓝[>] u, |g v - g u| ≤ 2 * η * (v - u) := by
  have hb := (hasDerivAt_iff_isLittleO.1 hd).bound hη
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with v hv hvu
  have hvu' : 0 < v - u := sub_pos.2 hvu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hvu', smul_eq_mul] at hv
  have h1 : |(v - u) * d| ≤ η * (v - u) := by
    rw [abs_mul, abs_of_pos hvu']
    nlinarith [abs_nonneg d]
  calc |g v - g u| = |(g v - g u - (v - u) * d) + (v - u) * d| := by congr 1; ring
    _ ≤ |g v - g u - (v - u) * d| + |(v - u) * d| := abs_add_le _ _
    _ ≤ η * (v - u) + η * (v - u) := add_le_add hv h1
    _ = 2 * η * (v - u) := by ring

/-- **The forward first-exit argument.** If `g`, `h` are continuous on `[a, b]` and have
derivatives of size `≤ η` at every `u ∈ [a, b)` where both are within `B ≥ 2η(b - a)` of their
values at `a`, then `|g u - g a|, |h u - h a| ≤ 2η(u - a)` on `[a, b]`. -/
theorem abs_sub_le_of_drift_forward {g h : ℝ → ℝ} {a b η B : ℝ} (hη : 0 < η)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hB : 2 * η * (b - a) ≤ B)
    (hder : ∀ u ∈ Ico a b, |g u - g a| ≤ B → |h u - h a| ≤ B →
      ∃ d e, HasDerivAt g d u ∧ HasDerivAt h e u ∧ |d| ≤ η ∧ |e| ≤ η) :
    ∀ u ∈ Icc a b, |g u - g a| ≤ 2 * η * (u - a) ∧ |h u - h a| ≤ 2 * η * (u - a) := by
  have hl : ContinuousOn (fun u : ℝ => 2 * η * (u - a)) (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hF₁ : ContinuousOn (fun u => 2 * η * (u - a) - |g u - g a|) (Icc a b) :=
    hl.sub (hg.sub continuousOn_const).abs
  have hF₂ : ContinuousOn (fun u => 2 * η * (u - a) - |h u - h a|) (Icc a b) :=
    hl.sub (hh.sub continuousOn_const).abs
  set S : Set ℝ := (fun u => 2 * η * (u - a) - |g u - g a|) ⁻¹' Ici 0 ∩
    (fun u => 2 * η * (u - a) - |h u - h a|) ⁻¹' Ici 0 with hS_def
  have hmem : ∀ u, u ∈ S ↔
      |g u - g a| ≤ 2 * η * (u - a) ∧ |h u - h a| ≤ 2 * η * (u - a) := by
    intro u
    simp only [hS_def, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]
  have hcl : IsClosed (S ∩ Icc a b) := by
    have e : S ∩ Icc a b =
        (Icc a b ∩ (fun u => 2 * η * (u - a) - |g u - g a|) ⁻¹' Ici 0) ∩
          (Icc a b ∩ (fun u => 2 * η * (u - a) - |h u - h a|) ⁻¹' Ici 0) := by
      ext u
      simp only [hS_def, mem_inter_iff]
      tauto
    rw [e]
    exact (hF₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
      (hF₂.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have ha : a ∈ S := (hmem a).2 ⟨by simp, by simp⟩
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro u ⟨huS, hu⟩
    obtain ⟨h1, h2⟩ := (hmem u).1 huS
    have hle : 2 * η * (u - a) ≤ B :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)) hB
    obtain ⟨d, e, hd, he, hdη, heη⟩ := hder u hu (h1.trans hle) (h2.trans hle)
    filter_upwards [eventually_abs_sub_le_of_hasDerivAt hd hdη hη,
      eventually_abs_sub_le_of_hasDerivAt he heη hη] with v hv1 hv2
    refine (hmem v).2 ⟨?_, ?_⟩
    · calc |g v - g a| = |(g v - g u) + (g u - g a)| := by congr 1; ring
        _ ≤ |g v - g u| + |g u - g a| := abs_add_le _ _
        _ ≤ 2 * η * (v - u) + 2 * η * (u - a) := add_le_add hv1 h1
        _ = 2 * η * (v - a) := by ring
    · calc |h v - h a| = |(h v - h u) + (h u - h a)| := by congr 1; ring
        _ ≤ |h v - h u| + |h u - h a| := abs_add_le _ _
        _ ≤ 2 * η * (v - u) + 2 * η * (u - a) := add_le_add hv2 h2
        _ = 2 * η * (v - a) := by ring
  intro u hu
  exact (hmem u).1 (hcl.Icc_subset_of_forall_mem_nhdsWithin ha hgt hu)

/-- **The two-sided first-exit argument.** As `abs_sub_le_of_drift_forward`, between `s` and
`σ` in either order. -/
theorem abs_sub_le_of_drift {g h : ℝ → ℝ} {s σ η B : ℝ} (hη : 0 < η)
    (hg : ContinuousOn g (uIcc s σ)) (hh : ContinuousOn h (uIcc s σ))
    (hB : 2 * η * |σ - s| ≤ B)
    (hder : ∀ u ∈ uIcc s σ, |g u - g s| ≤ B → |h u - h s| ≤ B →
      ∃ d e, HasDerivAt g d u ∧ HasDerivAt h e u ∧ |d| ≤ η ∧ |e| ≤ η) :
    |g σ - g s| ≤ 2 * η * |σ - s| ∧ |h σ - h s| ≤ 2 * η * |σ - s| := by
  rcases le_total s σ with hsσ | hσs
  · rw [uIcc_of_le hsσ] at hg hh hder
    rw [abs_of_nonneg (sub_nonneg.2 hsσ)] at hB ⊢
    exact abs_sub_le_of_drift_forward hη hg hh hB
      (fun u hu => hder u ⟨hu.1, hu.2.le⟩) σ ⟨hsσ, le_rfl⟩
  · rw [uIcc_of_ge hσs] at hg hh hder
    rw [abs_of_nonpos (sub_nonpos.2 hσs)] at hB ⊢
    have hmaps : MapsTo (fun u : ℝ => -u) (Icc (-s) (-σ)) (Icc σ s) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hg' : ContinuousOn (fun u => g (-u)) (Icc (-s) (-σ)) :=
      hg.comp continuousOn_neg hmaps
    have hh' : ContinuousOn (fun u => h (-u)) (Icc (-s) (-σ)) :=
      hh.comp continuousOn_neg hmaps
    have hB' : 2 * η * (-σ - -s) ≤ B := by linarith
    have key := abs_sub_le_of_drift_forward (g := fun u => g (-u)) (h := fun u => h (-u))
      hη hg' hh' hB' (fun u hu h1 h2 => by
        have hu' : -u ∈ Icc σ s := hmaps ⟨hu.1, hu.2.le⟩
        simp only [neg_neg] at h1 h2
        obtain ⟨d, e, hd, he, hdη, heη⟩ := hder (-u) hu' h1 h2
        refine ⟨d * -1, e * -1, hd.comp u (hasDerivAt_neg u), he.comp u (hasDerivAt_neg u),
          ?_, ?_⟩
        · rw [abs_mul, abs_neg, abs_one, mul_one]
          exact hdη
        · rw [abs_mul, abs_neg, abs_one, mul_one]
          exact heη) (-σ) ⟨by linarith, le_rfl⟩
    simp only [neg_neg] at key
    constructor
    · linarith [key.1]
    · linarith [key.2]

/-- **The band transport, in real variables.** Let `g = q`, `S = |y|²`, `f` along one static
worldline (as functions of the slab time) with `q + |y|² = 4τ(f - W)`, `τ = -u`, `-Y ≤ W ≤ 0`,
continuous on `[-3, -m]`, `0 < m ≤ 1/2`, with derivatives `≤ η` on the band
`q ≥ q₀/4`, `f ≤ G'`, `G' = (10(|G| + |Y|) + 1)/(4m)`. If `q(s) ≥ q₀`, `f(s) ≤ G` at
`s ∈ [-5/2, -1/2]`, then `q(σ) ≥ q₀/2` and `f(σ) ≤ G'` for `σ ∈ [s - 1/2, -m]`. -/
theorem radialBand_transport_real {g S f : ℝ → ℝ} {W Y q₀ G m η s σ : ℝ}
    (hm : 0 < m) (hm2 : m ≤ 1 / 2) (hη : 0 < η) (hη1 : η ≤ q₀ / 24)
    (hη2 : η ≤ 1 / 12) (hid : ∀ u, g u + S u = 4 * (-u) * (f u - W)) (hW0 : W ≤ 0)
    (hWY : -Y ≤ W)
    (hgc : ContinuousOn g (Icc (-3) (-m))) (hSc : ContinuousOn S (Icc (-3) (-m)))
    (hder : ∀ u ∈ Icc (-3 : ℝ) (-m), q₀ / 4 ≤ g u →
      f u ≤ (10 * (|G| + |Y|) + 1) / (4 * m) →
      ∃ d e, HasDerivAt g d u ∧ HasDerivAt S e u ∧ |d| ≤ η ∧ |e| ≤ η)
    (hs : s ∈ Icc (-5 / 2 : ℝ) (-1 / 2)) (hσ : σ ∈ Icc (s - 1 / 2) (-m))
    (hq : q₀ ≤ g s) (hf : f s ≤ G) :
    q₀ / 2 ≤ g σ ∧ f σ ≤ (10 * (|G| + |Y|) + 1) / (4 * m) := by
  set A₀ : ℝ := 10 * (|G| + |Y|) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  -- the potential bound from `q + |y|²`
  have hfb : ∀ u ∈ Icc (-3 : ℝ) (-m), g u + S u ≤ A₀ + 1 → f u ≤ (A₀ + 1) / (4 * m) := by
    intro u hu hgS
    have hu2 : m ≤ -u := by linarith [hu.2]
    rw [le_div_iff₀ (by positivity)]
    have h4 := hid u
    by_cases hf0 : f u ≤ 0
    · nlinarith
    · push Not at hf0
      nlinarith [mul_le_mul_of_nonneg_left hu2 hf0.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ -u) (by linarith : (0 : ℝ) ≤ -W)]
  -- the starting bound
  have hstart : g s + S s ≤ A₀ := by
    rw [hid s]
    have hfW : f s - W ≤ |G| + |Y| := by
      have := le_abs_self G
      have := le_abs_self Y
      linarith
    by_cases hneg : f s - W ≤ 0
    · nlinarith [hs.2]
    · push Not at hneg
      nlinarith [hs.1, hs.2]
  have hsub : uIcc s σ ⊆ Icc (-3 : ℝ) (-m) := by
    intro u hu
    rcases le_total s σ with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hσ.2]⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨by linarith [hu.1, hσ.1, hs.1], by linarith [hu.2, hs.2]⟩
  have hdist : |σ - s| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2, hs.1, hs.2]
  have hB : 2 * η * |σ - s| ≤ 6 * η := by nlinarith [abs_nonneg (σ - s)]
  obtain ⟨hgσ, hSσ⟩ := abs_sub_le_of_drift (g := g) (h := S) hη (hgc.mono hsub)
    (hSc.mono hsub) hB (fun u hu h1 h2 => by
      have hu' := hsub hu
      have h1' := abs_le.1 h1
      have h2' := abs_le.1 h2
      exact hder u hu' (by linarith [h1'.1]) (hfb u hu' (by linarith [h1'.2, h2'.2])))
  have hσ' : σ ∈ Icc (-3 : ℝ) (-m) := ⟨by linarith [hσ.1, hs.1], hσ.2⟩
  have hgσ' := abs_le.1 (hgσ.trans hB)
  have hSσ' := abs_le.1 (hSσ.trans hB)
  refine ⟨by linarith [hgσ'.1], ?_⟩
  exact hfb σ hσ' (by linarith [hSσ'.2, hgσ'.2])

/-! ## The children -/

variable (E) in
/-- **Child (A0): continuity along a static row worldline.** For rows satisfying (i)–(v) and
`t₂ < 0`, eventually in `j`, for every row point `x` the radial value `qⱼ(x, Tⱼ + σ)` and
`Σₖ yⱼ,ₖ(x, Tⱼ + σ)²` are continuous in `σ ∈ [-3, t₂]`.

*Why true.* Eventually `Dⱼ > 3`, so `[Tⱼ - 3, Tⱼ + t₂]` lies in the open part of the kernel slab
below the pole time. There the heat kernel `K(p, Tⱼ; x, ·)` is smooth and positive (the rows are
compact smooth Ricci flows on the slab, `IsEvolvingHeatKernelOn`), so `fⱼ = -log K - (n/2)
log(4πτ)` is continuous in time; `yⱼ,ₖ` are smooth on `[Tⱼ - Dⱼ, Tⱼ] × M`
(`WeakBckwdsRowHyps.smooth`); `Wⱼ` is a constant.

*Refute verdict.* Survives; it is a regularity statement with no geometric content. -/
def WeakBckwdsDevRowRadialContinuityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ᶠ j in atTop, ∀ x : (weakBckwdsDevSlabRows h L hξ hD j).M,
    ContinuousOn (fun σ => (weakBckwdsDevSlabRows h L hξ hD j).radial
        (y (L.subsequence (ξ j))) ((weakBckwdsDevSlabRows h L hξ hD j).T + σ) x)
        (Icc (-3) t₂) ∧
      ContinuousOn (fun σ => ∑ k, y (L.subsequence (ξ j)) k
        ((weakBckwdsDevSlabRows h L hξ hD j).T + σ) x ^ 2) (Icc (-3) t₂)

variable (E) in
/-- **Child (A1): pointwise drift on the band** (Bamler III, `eq_q_infty_idenitities`, l.5753,
and l.5828, at the row level). For rows satisfying (i)–(v), `q₁ > 0`, `G₁`, `t₂ < 0` and `η > 0`,
eventually in `j`: at every row point `x` and slab time `σ ∈ [-3, t₂]` with
`qⱼ(x, Tⱼ + σ) ≥ q₁` and `fⱼ(x, Tⱼ + σ) ≤ G₁`, the functions `σ ↦ qⱼ(x, Tⱼ + σ)` and
`σ ↦ Σₖ yⱼ,ₖ(x, Tⱼ + σ)²` are differentiable at `σ` with derivatives of size `≤ η`.

*Why true (route).* By b1 (i) (`WeakBckwdsDevRowRadialRadiusFloorStatement` at `(2q₁, G₁ - 1)`,
a per-slice row statement that uses no worldline, limit, survival or endpoint floor), the slab
curvature radius at `(x, σ)` is at least `c(q₁, G₁, t₂) > 0`. On `P(x, Tⱼ + σ; c/2)` Shi's
estimates bound all derivatives of the metric; local estimates for the conjugate heat equation
bound `∇ᵏ fⱼ` (a Harnack bound for `log K` and Schauder), and local estimates for the heat
equation bound `∇ᵏ yⱼ` (with `|y|² ≤ 4τ(f - W)` at `x` and the weighted Poincaré bound for the
`L²` size nearby). The kernel density is `≥ c'(G₁, Y) > 0` there and the ball volume is
`≥ c'' cⁿ` (entropy `≥ -Y`). The `εⱼ`-static, `εⱼ`-selfsimilar and strong splitting bounds are
weighted `L²` (or `L¹`) bounds on `[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ] ⊇ [Tⱼ - 4, Tⱼ + t₂]`; a function with
bounded derivatives and small integral on a parabolic ball of fixed size is pointwise small, so
`|Ric|`, `|τ(Δfⱼ + R) - n/2|`, `|τ(R + |∇fⱼ|²) - (fⱼ - Wⱼ)|` and `|Δyⱼ|` are `o(1)` at
`(x, Tⱼ + σ)`. With `∂_t fⱼ = -Δfⱼ + |∇fⱼ|² - R + n/(2τ)`:
`∂_σ qⱼ = -4(fⱼ - Wⱼ) + 4τ ∂_σ fⱼ - 2Σ yⱼ Δyⱼ = o(1)` and `∂_σ |yⱼ|² = 2Σ yⱼ Δyⱼ = o(1)`.

*Refute verdict.* Survives. Static flat cone rows `C(N) × ℝ^{n-2}`: `q = r²` and `y` are
constant in time, so both derivatives vanish. The pointwise upgrade is not available from the
integral hypotheses alone (a bubble of scale `δ` costs `≈ δ^{n-2}`), which is why the band and
the row floor are needed; at band points a bubble is excluded by b1 (i). -/
def WeakBckwdsDevRowRadialDriftStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₁ G₁ t₂ η : ℝ, 0 < q₁ → t₂ < 0 → 0 < η →
  ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (σ : ℝ), σ ∈ Icc (-3 : ℝ) t₂ →
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
        ((weakBckwdsDevSlabRows h L hξ hD j).T + σ) x →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + σ)
        (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x ≤ G₁ →
      ∃ d e : ℝ,
        HasDerivAt (fun u => (weakBckwdsDevSlabRows h L hξ hD j).radial
          (y (L.subsequence (ξ j))) ((weakBckwdsDevSlabRows h L hξ hD j).T + u) x) d σ ∧
        HasDerivAt (fun u => ∑ k, y (L.subsequence (ξ j)) k
          ((weakBckwdsDevSlabRows h L hξ hD j).T + u) x ^ 2) e σ ∧
        |d| ≤ η ∧ |e| ≤ η

/-! ## The assembly -/

/-- **b2-i over the continuity (A0) and the pointwise drift (A1).** With
`m = min(-t₂, 1/2)`, `η = min(q₀/24, 1/12)` and `G' = (10(|G| + |Y|) + 1)/(4m)`, apply (A0) and
(A1) on `[-3, -m]` (note `-m = max(t₂, -1/2)`), and `radialBand_transport_real` to the static
worldline of `x`, using `q + |y|² = 4τ(f - W)` (the definition of `LimitRow.radial`),
`W ≤ 0` (`limitRowNashNonpos`) and `W ≥ -Y` (`LimitRow.entropy`). -/
theorem weakBckwdsDevRowRadialTransport_of_children
    (hcont : WeakBckwdsDevRowRadialContinuityStatement.{u} E)
    (hdrift : WeakBckwdsDevRowRadialDriftStatement.{u} E) :
    WeakBckwdsDevRowRadialTransportStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  set m : ℝ := min (-t₂) (1 / 2) with hm_def
  have hm : 0 < m := lt_min (by linarith) (by norm_num)
  have hm2 : m ≤ 1 / 2 := min_le_right _ _
  have hmt : t₂ ≤ -m := by linarith [min_le_left (-t₂) (1 / 2)]
  set η : ℝ := min (q₀ / 24) (1 / 12) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  refine ⟨(10 * (|G| + |Y|) + 1) / (4 * m), ?_⟩
  filter_upwards [hcont n hn hn2 Y X D ε y U ψ h t L ξ hξ hD (-m) (by linarith),
    hdrift n hn hn2 Y X D ε y U ψ h t L ξ hξ hD (q₀ / 4) ((10 * (|G| + |Y|) + 1) / (4 * m))
      (-m) η (by linarith) (by linarith) hη] with j hcj hdj
  intro x s σ hs hσ hq hf
  obtain ⟨hgc, hSc⟩ := hcj x
  exact radialBand_transport_real
    (g := fun u => (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
      ((weakBckwdsDevSlabRows h L hξ hD j).T + u) x)
    (S := fun u => ∑ k, y (L.subsequence (ξ j)) k ((weakBckwdsDevSlabRows h L hξ hD j).T + u) x ^ 2)
    (f := fun u => kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + u)
      (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x)
    (W := pointedNashEntropy
      (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric (weakBckwdsDevSlabRows h L hξ hD j).K
      ((weakBckwdsDevSlabRows h L hξ hD j).T - 1) (weakBckwdsDevSlabRows h L hξ hD j).T
      (weakBckwdsDevSlabRows h L hξ hD j).p) (Y := Y)
    hm hm2 hη (min_le_left _ _) (min_le_right _ _)
    (fun u => by simp only [LimitRow.radial]; ring)
    (limitRowNashNonpos Y _) (weakBckwdsDevSlabRows h L hξ hD j).entropy
    hgc hSc
    (fun u hu h1 h2 => hdj x u hu h1 h2) hs ⟨hσ.1, hσ.2.trans hmt⟩ hq hf

end RicciFlow.Bamler.Structure
