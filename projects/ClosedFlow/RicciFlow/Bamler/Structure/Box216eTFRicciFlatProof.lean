/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216eClosure
import RicciFlow.Bamler.Structure.Box218TFRicciFlatProof

/-! # ConeALE box #10′, child 2: `Box216eTFRicciFlatStatement` over `R ≡ 0` on blow-ups

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16(e) (l.727–728) and the end of
the proof of Theorem 2.16 (l.7644–7646). The route is that of the 2.18(e) analogue
(`Box218TFRicciFlatProof.lean`, l.7660–7661 of the proof of Theorem 2.18): "blowups of `𝒳` have
`R = 0` on the regular part and therefore, by the evolution equation for `R`, we obtain that
`Ric = 0` on the regular part of blowups".

The frozen target `Box216eTFRicciFlatStatement` (`Box216eClosure.lean`) is closed here over one
named child:

* `Box216eTFScalarZeroStatement` (open): if `R ≡ 0` on `ℛ ⊂ 𝒳`, the scalar curvature of every
  chart of the regular part of a tangent flow `Q|_{t<0}` vanishes identically.

Proved here:

* `RicciFlowSpacetime.scalarCurv_eq_zero_of_isRicciFlat`: `Ric ≡ 0` gives `R ≡ 0` chart by chart
  (`R` is the orthonormal trace of `Ric`).
* `box216eTFRicciFlat_of_scalarZero`: the target over the child, through the proved
  `RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero` (`∂_t R = ΔR + 2|Ric|²`); the times of
  `Q|_{t<0}` are `(-∞, 0)`, which is open.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## `Ric ≡ 0` gives `R ≡ 0` -/

/-- **`Ric ≡ 0` in every chart gives `R ≡ 0` in every chart** of a Ricci flow spacetime: the
scalar curvature is the orthonormal trace of the Ricci tensor (`scalarCurv`). -/
theorem RicciFlowSpacetime.scalarCurv_eq_zero_of_isRicciFlat {I : Set ℝ} {𝓜 : Type*}
    [TopologicalSpace 𝓜] {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜}
    (h : 𝓢.IsRicciFlat) :
    ∀ φ ∈ 𝓢.atlas, ∀ (hφ : φ.dim ≠ 0) (p : φ.Carrier × φ.times),
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
      scalarCurv (I := 𝓡 φ.dim) (φ.metric p.2) p.1 = 0 := by
  intro φ hφa hφ p
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
  exact Finset.sum_eq_zero fun i _ => h φ hφa hφ p _ _

/-! ## The child and the target -/

/-- **Child (`R ≡ 0` on the regular part of a tangent flow of a scalar-flat limit).** If the
scalar curvature vanishes on every chart of the regular part `ℛ` of a noncollapsed `𝔽`-limit
`𝒳`, then for every fully defined, future continuous, `H_n`-concentrated tangent flow `Q` of `𝒳`
at a point `y ∈ 𝒳_t` along scales `λ_k → ∞`, the scalar curvature of the Ricci flow of every
chart of the regular part of `Q|_{t<0}` vanishes at every chart point (charts of dimension `0`
are excluded, as in `IsRicciFlat`). Under `Ric ≡ 0` on `ℛ` the hypothesis holds by
`RicciFlowSpacetime.scalarCurv_eq_zero_of_isRicciFlat`.
*Source:* proof of Theorem 2.16, l.7537–7563 (the claim `∫∫ |Ric|² dν dt → 0` on compact
windows; its proof uses only `R = 0` on `ℛ`: "since `Ric = 0` on `ℛ`, we can find subsets
`Y_i ⊂ M_i × [T'_1, T'_2]` with `sup_{Y_i} |R| → 0`" and complementary `ν`-mass `→ 0`), and
l.7644–7646 (assertion (e) from Theorem 2.6 and Addendum 2.7 for the tangent flow); the 2.18
analogue, l.7660–7661 ("blowups of `𝒳` have `R = 0` on the regular part").
*Why true:* by Addendum 2.7 (`bamStruct_add_2_7_Statement`), `Q` is the `𝔽`-limit of the
parabolic rescalings `(M_{i_k}, λ_k² g_{i_k})` of a diagonal sequence of rows, based at points
`y_{i_k} → y`, and by Theorem 2.5 (`bamStruct_thm_2_5_Statement`) for this limit the
convergence is smooth on `ℛ_Q`. The scale-invariant `L²` bound of `R` (Proposition
`Prop_improved_L2`) holds for the rescaled rows on compact windows `[T'_1, T'_2] ⊂ (-∞, 0)`.
For each fixed `k`, smooth convergence on `ℛ ⊂ 𝒳` with `R = 0` there and `ν_{y; s}(𝒮_s) = 0`
give, for `i` large, a set of rescaled `ν`-mass `≥ 1 - 1/k` on which `|R| ≤ λ_k² / k`, i.e. the
rescaled `|R|` is `≤ 1/k`; choosing `i_k` along the diagonal, `∫∫ |R| dν → 0` on the rescaled
rows by Cauchy–Schwarz against the `L²` bound. On a compact subset of a chart of `ℛ_Q` the
rescaled rows converge smoothly and `ν` has a positive continuous density, so Fatou gives
`R = 0` there at almost every chart time, and at every chart time by continuity of `R` in the
chart's smooth Ricci flow. -/
def Box216eTFScalarZeroStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    (∀ φ ∈ L.regSpacetime.atlas, ∀ (hφ : φ.dim ≠ 0) (p : φ.Carrier × φ.times),
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
      scalarCurv (I := 𝓡 φ.dim) (φ.metric p.2) p.1 = 0) →
    ∀ (t : L.limit.times) (y : L.flow.Slice t) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
        Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
        Q.flow.IsHConcentrated (bamlerHn n) →
        ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
            (bamlerHn n))
          (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
          (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
          ∀ φ ∈ (hconc.regularPartSpacetime hI hIn).atlas, ∀ (hφ : φ.dim ≠ 0)
            (p : φ.Carrier × φ.times),
            have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) :=
              ⟨by simpa using hφ⟩
            scalarCurv (I := 𝓡 φ.dim) (φ.metric p.2) p.1 = 0

/-- **`Box216eTFRicciFlatStatement` over `Box216eTFScalarZeroStatement`.** `Ric ≡ 0` on `ℛ`
gives `R ≡ 0` on `ℛ` (trace); the child gives `R ≡ 0` on the regular part of `Q|_{t<0}`, whose
times are `(-∞, 0)` (`restrict_Iio_times_of_fullyDefined`), an open set, so the evolution
equation of `R` gives `Ric ≡ 0` there
(`RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero`). -/
theorem box216eTFRicciFlat_of_scalarZero (h0 : Box216eTFScalarZeroStatement) :
    Box216eTFRicciFlatStatement := by
  intro n _ Y₀ τ₀ Tinf L hRic t y lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn
  refine RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero _ ?_
    (@h0 n _ Y₀ τ₀ Tinf L (RicciFlowSpacetime.scalarCurv_eq_zero_of_isRicciFlat hRic) t y lam
      hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn)
  rw [restrict_Iio_times_of_fullyDefined hfd]
  exact isOpen_Iio

end RicciFlow.Bamler.Structure
