/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218TangentFlowProof
import RicciFlow.Geometry.RicciFlowSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi

/-! # ConeALE box #7, child 2: `Box218TFRicciFlatStatement` over `R ≡ 0`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 2.18, l.7654–7661:
"the scalar curvature on `ℛ_X` is locally bounded; so blowups of `𝒳` have `R = 0` on the
regular part and therefore, by the evolution equation for `R`, we obtain that `Ric = 0` on the
regular part of blowups".

The frozen target `Box218TFRicciFlatStatement` (`Box218TangentFlowProof.lean`) is closed here
over one named child:

* `Box218TFScalarZeroStatement` (open): under the hypotheses of the target, the scalar curvature
  of every chart of the regular part of `Q|_{t<0}` vanishes identically (`R ≡ 0` on `ℛ`).

The second half of the source's sentence is proved outright:

* `ricciTensor_eq_zero_of_scalarCurv_eq_zero` (proved): on a smooth Ricci flow with `R ≡ 0`,
  `Ric ≡ 0` at every interior time, from `∂_t R = ΔR + 2|Ric|²` (DifferentialGeometry's
  `scalarEvolution_of_isSolution`, through the bridge `IsRicciFlowOn.isSolutionOn_closed`).
* `RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero` (proved): the same chart by chart on a
  Ricci flow spacetime over an open set of times, where every chart time is interior.
* `box218TFRicciFlat_of_scalarZero` (proved): the target over the child; the times of
  `Q|_{t<0}` are `(-∞, 0)`, which is open.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## `R ≡ 0` gives `Ric ≡ 0` along a smooth Ricci flow -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- **`R ≡ 0` forces `Ric ≡ 0` along a smooth Ricci flow** (Bamler III, l.7661, "by the
evolution equation for `R`"). If `(g_s)_{s ∈ J}` is a smooth Ricci flow whose scalar curvature
vanishes at every time of `J` and every point, then `Ric_{g_t} = 0` at every interior time `t`
of `J`: the evolution equation `∂_t R = ΔR + 2|Ric|²` at `t` reads `0 = 0 + 2|Ric|²`. -/
theorem ricciTensor_eq_zero_of_scalarCurv_eq_zero {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J)
    (hR : ∀ s ∈ J, ∀ y : M, scalarCurv (I := I) (g s) y = 0) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (v w : TangentSpace I x) : ricciTensor (I := I) (g t) x v w = 0 := by
  obtain ⟨c, d, hcd, htcd, hsub, hS⟩ := hg.exists_isSolutionOn_closed_of_mem_interior ht
  set S := RicciFlow.Geometry.toSolutionOn g (RealTimeInterval.closed c d hcd.le) with hSdef
  have hev := PDE.RicciFlow.scalarEvolution_of_isSolution S hS (PDE.RicciFlow.flowG S)
    (fun _ => rfl) (fun _ => rfl) ⟨t, htcd⟩ x
  have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds htcd.1 htcd.2
  have hzero : ∀ s ∈ J, S.scalar s = fun _ => 0 := by
    intro s hs
    funext y
    exact (metricScalar_eq_scal (I := I) (g s) y).trans (hR s hs y)
  have hd : HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (PDE.RicciFlow.flowG S) t (S.scalar t) x +
        2 * Tensor0SBundle.normSq0S (S.family.metric t) x 2 ((S.ricci t) x)) t :=
    hev.hasDerivAt hnhds
  have hd0 : HasDerivAt (fun s => S.scalar s x) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    rw [hzero s (hsub hs)]
  have heq := hd.unique hd0
  have hlap : laplacianAt (PDE.RicciFlow.flowG S) t (S.scalar t) x = 0 := by
    rw [hzero t (interior_subset ht)]
    exact Geometry.Operator.laplacian_const _ _ 0 x
  rw [hlap, zero_add] at heq
  have hq : Tensor0SBundle.normSq0S (I := I) (g t) x 2 (metricRicciAt (I := I) (g t) x) = 0 := by
    have h2 : Tensor0SBundle.normSq0S (S.family.metric t) x 2 ((S.ricci t) x) = 0 := by
      linarith
    exact h2
  have hquad : ∀ u : TangentSpace I x, ricciTensor (I := I) (g t) x u u = 0 := by
    intro u
    have hb := tensor02_quadForm_abs_le_normSq0S (g t) (metricRicciAt (I := I) (g t) x) u
    rw [hq, Real.sqrt_zero, mul_zero, zero_mul] at hb
    have hu := abs_nonpos_iff.mp hb
    rwa [metricRicciAt_apply_eq_ricciTensor] at hu
  have h1 := hquad (v + w)
  simp only [map_add, add_apply] at h1
  rw [hquad v, hquad w, ricciTensor_symm (I := I) (g t) x w v] at h1
  linarith

end Smooth

/-! ## Chart by chart on a Ricci flow spacetime -/

/-- **`R ≡ 0` in every chart gives `Ric ≡ 0`** on a Ricci flow spacetime over an open set of
times `I`. Each chart time set `I'` is open in `I`, hence open, so every chart time is interior
and `ricciTensor_eq_zero_of_scalarCurv_eq_zero` applies to the chart's Ricci flow. -/
theorem RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero {I : Set ℝ} {𝓜 : Type*}
    [TopologicalSpace 𝓜] (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) (hIo : IsOpen I)
    (hR : ∀ φ ∈ 𝓢.atlas, ∀ (hφ : φ.dim ≠ 0) (p : φ.Carrier × φ.times),
      have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
      scalarCurv (I := 𝓡 φ.dim) (φ.metric p.2) p.1 = 0) :
    𝓢.IsRicciFlat := by
  intro φ hφa hφ p v w
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim))) := ⟨by simpa using hφ⟩
  have hint : (p.2 : ℝ) ∈ interior φ.times := by
    rw [mem_interior_iff_mem_nhds]
    have h := φ.times_mem_nhdsWithin p.2 p.2.2
    rwa [hIo.nhdsWithin_eq (φ.times_subset p.2.2)] at h
  exact ricciTensor_eq_zero_of_scalarCurv_eq_zero φ.isRicciFlowOn
    (fun s hs y => hR φ hφa hφ (y, ⟨s, hs⟩)) hint p.1 v w

/-! ## The child and the target -/

/-- **Child (`R ≡ 0` on the regular part of a constant-entropy tangent flow).** Under the
hypotheses of `Box218TFRicciFlatStatement` (`𝒩_{x_∞}(τ) = W` on `(0, T_∞)`; `Q` a fully
defined, future continuous, `H_n`-concentrated tangent flow of `𝒳` at `y ∈ 𝒳_t` along scales
`λ_k → ∞`), the scalar curvature of the Ricci flow of every chart of the regular part of
`Q|_{t<0}` vanishes at every chart point (charts of dimension `0` are excluded, as in
`IsRicciFlat`).
*Source:* proof of Theorem 2.18, l.7654–7661: "Due to selfsimilarity of `ℛ` and the fact that
`R` is bounded from below, we must have `R ≥ 0` on `ℛ`" (l.7654); the soliton identity
`-τ(R + |∇f|²) + f = W` of (2.19) gives bounds on `f`, then on `|∇f|` and `R`, on bounded
subsets of time-slices (l.7655–7656); "the scalar curvature on `ℛ_X` is locally bounded; so
blowups of `𝒳` have `R = 0` on the regular part" (l.7660–7661).
*Why true:* `0 ≤ R ≤ C` near `y` on `ℛ` of `𝒳`, so the parabolic rescalings by `λ_k` have
`0 ≤ R ≤ C λ_k^{-2}` on regions exhausting the corresponding regions of the blow-up. By
Theorem 2.5 the convergence to `Q` is smooth on the regular part of `Q`, so `R = 0` on every
chart of `ℛ(Q)` at almost every chart time, and at every chart time by continuity of `R` in
the chart's smooth Ricci flow. Being chart-wise, the statement does not depend on the choice
of representative of `Q` at a null set of times beyond this continuity. -/
def Box218TFScalarZeroStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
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

/-- **`Box218TFRicciFlatStatement` over `Box218TFScalarZeroStatement`.** The times of
`Q|_{t<0}` are `(-∞, 0)` (`restrict_Iio_times_of_fullyDefined`), which is open, so `R ≡ 0` in
every chart gives `Ric ≡ 0` (`RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero`). -/
theorem box218TFRicciFlat_of_scalarZero (h0 : Box218TFScalarZeroStatement) :
    Box218TFRicciFlatStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW t y lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn
  refine RicciFlowSpacetime.isRicciFlat_of_scalarCurv_eq_zero _ ?_
    (@h0 n _ Y₀ τ₀ Tinf L W hW t y lam hlam hlim Q hQ hfd hfc hconcQ hconc hI hIn)
  rw [restrict_Iio_times_of_fullyDefined hfd]
  exact isOpen_Iio

end RicciFlow.Bamler.Structure
