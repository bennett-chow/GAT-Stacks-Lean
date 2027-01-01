/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Analysis.Parabolic.JointHeatBarrier
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-!
# The local pairing of a heat subsolution with a conjugate heat solution

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.19
(`Lem_HK_regular_weak`), the Claim in its proof (arXiv v2 source `synthflow31-arxiv-2.tex`,
around lines 5205–5225). For a barrier `u` (`□ u ≤ 0` in the barrier sense, `0 ≤ u ≤ 1`, compact
support in a parabolic neighbourhood of the regular part) and the density `v` of a conjugate heat
flow (`□* v = 0`),
`d/dt ∫ u_t v_t dg_t = ∫ ((□ u_t) v_t - u_t (□* v_t)) dg_t ≤ 0`, so `t ↦ ∫ u_t v_t dg_t` is
nonincreasing, and
`μ_0(B(x'(0), c₀)) ≥ ∫ u_0 dμ_0 ≥ ∫ u_t dμ_t ≥ c₁ μ_t(B(x'(t), c₁))` for `dμ_t = v_t dg_t`.

## Setting

`M` is a boundaryless manifold, Hausdorff and σ-compact, **not necessarily compact**; `g` is a
family of metrics smooth on the closed slab `[a, b]` (DifferentialGeometry's
`MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g`; along a Ricci flow it follows from
`IsRicciFlowOn.locallySmooth` and `MetricFamilyLocallySmoothOn.metricFamilySmoothOn`). Compactness
of `M` is replaced by compact support of `u`: `u t x = 0` for `t ∈ [a, b]` and `x ∉ K`, `K`
compact. The conjugate heat solution is the repository's `IsConjugateHeatOn g a b v`,
`-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v`, which along a Ricci flow is Bamler's
`□* v = 0` (`IsRicciFlowOn.isConjugateHeatOn_iff`); `v ≥ 0` is needed only on `K`. Integrals are
against `riemannianVolumeMeasure I M (g t)` with the Borel structure `borelOf M`, as in the
regular-chart measure files.

## Results

* `hasDerivAt_integral_mul_of_isConjugateHeatOn` (P): for `u` jointly `C¹` on `(a, b) × M` with
  smooth slices and compact support, `d/dt ∫ u_t v_t dg_t = ∫ (□ u_t) v_t dg_t` at every
  `t ∈ (a, b)`. This is the first equality of the Claim, with `□* v = 0`. The proof is the first
  variation of the volume with compact support, the product rule, the conjugate heat equation and
  Green's second identity for a compactly supported function.
* `antitoneOn_integral_mul_of_heatOperator_nonpos` (P): if moreover `u` is continuous on the closed
  slab and `□ u ≤ 0` classically, then `t ↦ ∫ u_t v_t dg_t` is antitone on `[a, b]`.
* `LocalViscosityPairing I M` (**label K, not proved here**): for a boundaryless model, the same
  monotonicity for every continuous, compactly supported viscosity heat subsolution
  (`IsViscosityHeatSubsolutionOn`). This is the barrier-sense statement the Claim uses. It is
  true: a continuous viscosity subsolution of the linear heat equation with smooth coefficients
  is a distributional subsolution (Ishii's equivalence of viscosity and distribution solutions),
  and testing the distributional inequality against `χ(t) v` with `χ` a time cutoff gives the
  monotonicity. Its proof needs local solvability of the heat equation or a regularization
  theory, which the repository does not have on non-compact manifolds. `K` is a hypothesis of
  the barrier results below, never an assumption of P.
* `antitoneOn_integral_mul_of_isBarrierHeatSubsolutionOn` (K ⇒): the barrier-sense pairing, via
  the proved `IsBarrierHeatSubsolutionOn.isViscosityHeatSubsolutionOn`.
* `isBarrierHeatSubsolutionOn_of_contMDiffOn`: a jointly `C²` classical subsolution near the slab
  is a barrier subsolution, so the class of K contains the smooth class of P.
* `lintegral_ofReal_chain` (C, abstract): `c ν(B) ≤ ∫ h dν ≤ ∫ f dμ ≤ μ(A)` for `f ≤ 1` vanishing
  off `A`, `h ≥ c` on `B`, given the middle inequality.
* `withDensity_chain_of_antitoneOn` (C): the chain of the Claim for
  `μ_t = (dg_t).withDensity v_t`, from the monotone pairing;
  `withDensity_chain_of_heatOperator_nonpos` (P + C) and
  `withDensity_chain_of_isBarrierHeatSubsolutionOn` (K + C) supply the monotonicity.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature hiding heatOperator
open DifferentialGeometry.Geometry.Connection (LeviCivita)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem (green_second_identity_of_hasCompactSupport)
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix)
open DifferentialGeometry.Analysis.Parabolic
  (heatOperator IsBarrierHeatSubsolutionOn IsViscosityHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn leviCivitaFamily borelOf
  borelSpace_borelOf)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

section Abstract

/-- **The chain of the Claim of Lemma 9.19, abstract form (C).** For measures `μ`, `ν`, a
function `f ≤ 1` vanishing off `A` and a function `h ≥ c` on `B`, the inequality
`∫ h dν ≤ ∫ f dμ` (read in `[0, ∞]` through `ENNReal.ofReal`) extends to
`c ν(B) ≤ ∫ h dν ≤ ∫ f dμ ≤ μ(A)`. -/
theorem lintegral_ofReal_chain {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f h : X → ℝ}
    {A B : Set X} {c : ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf1 : ∀ x, f x ≤ 1) (hfA : ∀ x ∉ A, f x = 0) (hhB : ∀ x ∈ B, c ≤ h x)
    (hle : ∫⁻ x, ENNReal.ofReal (h x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ) :
    ENNReal.ofReal c * ν B ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν ∧
      ∫⁻ x, ENNReal.ofReal (h x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ ∧
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ μ A := by
  refine ⟨?_, hle, ?_⟩
  · calc ENNReal.ofReal c * ν B = ∫⁻ _ in B, ENNReal.ofReal c ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (h x) ∂ν :=
          setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal (hhB x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν := setLIntegral_le_lintegral _ _
  · calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, A.indicator 1 x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ A
          · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hf1 x)
          · rw [hfA x hx, ENNReal.ofReal_zero]
            exact zero_le
      _ = μ A := lintegral_indicator_one hA

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [local instance] borelOf

section Support

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A smooth function vanishing off a closed set has vanishing Laplacian off that set. -/
private theorem laplacian_eq_zero_of_notMem (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K : Set M} (hK : IsClosed K) (hzero : ∀ x ∉ K, f x = 0)
    {x : M} (hx : x ∉ K) : laplacian (LeviCivita g) g f x = 0 := by
  have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hzero y hy
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hf.contMDiffAt contMDiffAt_const heq]
  exact laplacian_const _ _ 0 x

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The heat operator of a function vanishing off a closed set, at times of an open interval
where this holds, vanishes off that set. -/
private theorem heatOperator_eq_zero_of_notMem (g : ℝ → SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) {K : Set M} (hK : IsClosed K)
    (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, u s x = 0) {x : M} (hx : x ∉ K) :
    heatOperator g u t x = 0 := by
  have htime : (fun s => u s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hzero s hs x hx
  unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
  rw [htime.deriv_eq, deriv_const,
    laplacian_eq_zero_of_notMem (g t) hus hK (hzero t ht) hx, sub_zero]

end Support

omit [I.Boundaryless] in
/-- **Continuity of the pairing.** For `u` continuous on `[a, b] × M` and vanishing off a compact
set and `v` continuous on `[a, b] × M`, the pairing `t ↦ ∫ u_t v_t dg_t` is continuous on
`[a, b]`. -/
theorem continuousOn_integral_mul_of_compact_support {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) :
    ContinuousOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b) :=
  continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => hg.chartGramMatrix_continuousOn_carrier α i j) (fun t x => u t x * v t x)
    (huc.mul hvc) hK fun s hs x hx => by simp only [hzero s hs x hx, zero_mul]

/-- **The derivative of the pairing (P), the first equality of the Claim of Lemma 9.19.** Let `g`
be smooth on `[a, b]`, `u` jointly `C¹` on `(a, b) × M` with smooth slices and vanishing off a
compact set `K` at the times of `(a, b)`, and `v` a classical solution of the conjugate heat
equation on `[a, b]`. Then at every `t ∈ (a, b)`,
`d/dt ∫ u_t v_t dg_t = ∫ (□ u_t) v_t dg_t`, where `□ u = ∂_t u - Δ_{g_t} u` is `heatOperator`. -/
theorem hasDerivAt_integral_mul_of_isConjugateHeatOn {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hzero : ∀ t ∈ Ioo a b, ∀ x ∉ K, u t x = 0)
    (hv : IsConjugateHeatOn g a b v) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, u s x * v s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, heatOperator g u t x * v t x ∂riemannianVolumeMeasure I M (g t)) t := by
  have := borelSpace_borelOf M
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (g t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hG : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := fun α i j =>
    MetricFamilySmoothOn.chartGramMatrix_contDiffOn
      (G := (leviCivitaFamily g).restrict (RealTimeInterval.closed a b hab)) hg subset_rfl α i j
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => u p.1 p.2 * v p.1 p.2) (Ioo a b ×ˢ univ) :=
    hu.mul (hv.jointSmooth.of_le (by simp))
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support g isOpen_Ioo hG
    (fun r x => u r x * v r x) hf hK
    (fun s hs x hx => by simp only [hzero s hs x hx, zero_mul]) ht
  simp only [riemannianMeasureFamily_def] at hd
  refine hd.congr_deriv ?_
  -- regularity of the slices at time `t`
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hut := hus t ht
  have hvt := hv.sliceSmooth t htI
  have hKc : IsClosed K := hK.isClosed
  have hlu (x : M) : laplacian (LeviCivita (g t)) (g t) (u t) x = ΔG (g t) ⟨_, hut⟩ x :=
    laplacian_levi_eq (g t) hut x
  have hlv (x : M) : laplacian (LeviCivita (g t)) (g t) (v t) x = ΔG (g t) ⟨_, hvt⟩ x :=
    laplacian_levi_eq (g t) hvt x
  have hcont_lu : Continuous fun x => laplacian (LeviCivita (g t)) (g t) (u t) x := by
    simpa only [hlu] using (Δ_g_contMDiff (g t) ⟨_, hut⟩).continuous
  have hcont_lv : Continuous fun x => laplacian (LeviCivita (g t)) (g t) (v t) x := by
    simpa only [hlv] using (Δ_g_contMDiff (g t) ⟨_, hvt⟩).continuous
  -- the time derivative of `u` at time `t`
  have hut_deriv (x : M) : HasDerivAt (fun r => u r x) (deriv (fun r => u r x) t) t := by
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2) (t, x) :=
      hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    have hline : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun r => u r x) t :=
      hat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact ((contMDiffAt_iff_contDiffAt.mp hline).differentiableAt (by simp)).hasDerivAt
  have hcont_dt : Continuous fun x => deriv (fun r => u r x) t := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2) (t, x) :=
      hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    have h0 := DifferentialGeometry.timeDeriv_smoothAt (m := 0) hat (by simp)
    exact h0.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  -- the pointwise identity
  have hpt (x : M) : deriv (fun r => u r x * v r x) t +
      (1 / 2) * traceTimeDerivMetric I g t x * (u t x * v t x) =
        heatOperator g u t x * v t x +
          (v t x * laplacian (LeviCivita (g t)) (g t) (u t) x -
            u t x * laplacian (LeviCivita (g t)) (g t) (v t) x) := by
    have hm : HasDerivAt (fun r => u r x * v r x) (deriv (fun r => u r x) t * v t x +
        u t x * (-sliceLaplacian g t (v t) x -
          (1 / 2) * traceTimeDerivMetric I g t x * v t x)) t :=
      (hut_deriv x).mul (hv.equation t ht x)
    rw [hm.deriv]
    unfold DifferentialGeometry.Analysis.Parabolic.heatOperator sliceLaplacian
    ring
  -- integrability of the two parts
  have hA : Integrable (fun x => heatOperator g u t x * v t x)
      (riemannianVolumeMeasure I M (g t)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK fun x hx => ?_)
    · exact (hcont_dt.sub hcont_lu).mul hvt.continuous
    · rw [heatOperator_eq_zero_of_notMem g ht hut hKc hzero hx, zero_mul]
  have hB : Integrable (fun x => v t x * laplacian (LeviCivita (g t)) (g t) (u t) x -
      u t x * laplacian (LeviCivita (g t)) (g t) (v t) x) (riemannianVolumeMeasure I M (g t)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK fun x hx => ?_)
    · exact (hvt.continuous.mul hcont_lu).sub (hut.continuous.mul hcont_lv)
    · rw [laplacian_eq_zero_of_notMem (g t) hut hKc (hzero t ht) hx, hzero t ht x hx]
      ring
  -- Green's second identity for the compactly supported slice `u_t`
  have hcs : HasCompactSupport (u t) := HasCompactSupport.intro hK (hzero t ht)
  have hgreen := green_second_identity_of_hasCompactSupport (g t) hut hvt (Or.inl hcs)
  have hB0 : ∫ x, (v t x * laplacian (LeviCivita (g t)) (g t) (u t) x -
      u t x * laplacian (LeviCivita (g t)) (g t) (v t) x) ∂riemannianVolumeMeasure I M (g t) =
        0 := by
    have hneg : (fun x => v t x * laplacian (LeviCivita (g t)) (g t) (u t) x -
        u t x * laplacian (LeviCivita (g t)) (g t) (v t) x) =
          fun x => -(u t x * ΔG (g t) ⟨_, hvt⟩ x - v t x * ΔG (g t) ⟨_, hut⟩ x) := by
      funext x
      rw [hlu, hlv]
      ring
    rw [hneg, integral_neg, hgreen, neg_zero]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hA hB, hB0, add_zero]

/-- **The local pairing lemma, smooth case (P).** Let `M` be a boundaryless, Hausdorff,
σ-compact manifold (not necessarily compact), `g` smooth on `[a, b]`, and `u` a classical heat
subsolution with compact support: jointly `C¹` on `(a, b) × M` with smooth slices, continuous on
`[a, b] × M`, vanishing off a compact set `K` at all times of `[a, b]`, and `□ u ≤ 0` on
`(a, b) × M`. Let `v` be a classical solution of the conjugate heat equation on `[a, b]` with
`v ≥ 0` on `K` at the times of `(a, b)`. Then `t ↦ ∫ u_t v_t dg_t` is antitone on `[a, b]`. -/
theorem antitoneOn_integral_mul_of_heatOperator_nonpos {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, heatOperator g u t x ≤ 0)
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Ioo a b, ∀ x ∈ K, 0 ≤ v t x) :
    AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b) := by
  have hzero' : ∀ t ∈ Ioo a b, ∀ x ∉ K, u t x = 0 := fun t ht => hzero t (Ioo_subset_Icc_self ht)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := hasDerivAt_integral_mul_of_isConjugateHeatOn hab hg hK
    hu hus hzero' hv ht
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (continuousOn_integral_mul_of_compact_support hab hg hK huc hv.jointCont hzero) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    refine integral_nonpos fun x => ?_
    by_cases hx : x ∈ K
    · exact mul_nonpos_of_nonpos_of_nonneg (hheat t ht x) (hv0 t ht x hx)
    · simp only [heatOperator_eq_zero_of_notMem g ht (hus t ht) hK.isClosed hzero' hx, zero_mul,
        Pi.zero_apply, le_refl]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **A smooth classical subsolution is a barrier subsolution.** If `u` is jointly `C²` on an open
set containing `[a, b] × M` and `□ u ≤ 0` on `[a, b] × M`, then `u` is its own lower barrier at
every point, so `IsBarrierHeatSubsolutionOn g u a b`. -/
theorem isBarrierHeatSubsolutionOn_of_contMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {a b : ℝ} {U : Set (ℝ × M)} (hU : IsOpen U)
    (hsub : Icc a b ×ˢ (univ : Set M) ⊆ U)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (fun p : ℝ × M => u p.1 p.2) U)
    (hheat : ∀ t ∈ Icc a b, ∀ x, heatOperator g u t x ≤ 0) :
    IsBarrierHeatSubsolutionOn g u a b := fun t ht x =>
  ⟨u, U, hU, hsub ⟨ht, mem_univ x⟩, hu, rfl, Eventually.of_forall fun _ => le_rfl, hheat t ht x⟩

variable (I M) in
/-- **Label K: the local pairing for viscosity heat subsolutions (not proved here).** If the model
`I` is boundaryless, then on the manifold `M`: for every family `g` smooth on a closed slab
`[a, b]`, every `u` continuous on
`[a, b] × M`, vanishing off a compact set `K` at all times of `[a, b]`, and a viscosity heat
subsolution on `(a, b]` (`IsViscosityHeatSubsolutionOn`), and every classical solution `v` of the
conjugate heat equation on `[a, b]` with `v ≥ 0` on `K`, the pairing `t ↦ ∫ u_t v_t dg_t` is
antitone on `[a, b]`.

This is the barrier-sense step of the Claim of Bamler's Lemma 9.19 (barrier subsolutions are
viscosity subsolutions: `IsBarrierHeatSubsolutionOn.isViscosityHeatSubsolutionOn`). It is a true,
standard statement: continuous viscosity subsolutions of the linear heat equation with smooth
coefficients are distributional subsolutions (Ishii), and the distributional inequality tested
against `χ(t) v`, `χ` a cutoff in time, is the monotonicity; the smooth case is
`antitoneOn_integral_mul_of_heatOperator_nonpos`. It is recorded as a hypothesis because its proof
needs local solvability of the heat equation or a regularization theory on non-compact manifolds,
which the repository lacks. The premise `I.Boundaryless` keeps the statement in the setting where
it is standard (no boundary conditions); for a model with boundary the proposition is vacuous. -/
def LocalViscosityPairing : Prop :=
  I.Boundaryless → ∀ (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (hab : a ≤ b),
    MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g →
    ∀ (u v : ℝ → M → ℝ) (K : Set M), IsCompact K →
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) →
      IsViscosityHeatSubsolutionOn g u a b →
      IsConjugateHeatOn g a b v → (∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x) →
      AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b)

/-- **The local pairing lemma for viscosity subsolutions, from K.** -/
theorem LocalViscosityPairing.antitoneOn (hK' : LocalViscosityPairing I M)
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0)
    (hvisc : IsViscosityHeatSubsolutionOn g u a b)
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x) :
    AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b) :=
  hK' ‹_› g a b hab hg u v K hK huc hzero hvisc hv hv0

/-- **The local pairing lemma in the barrier sense, from K.** The barrier version of the Claim of
Lemma 9.19: for `u` continuous on `[a, b] × M`, vanishing off a compact set, and a heat
subsolution in the barrier sense (`IsBarrierHeatSubsolutionOn`), and `v ≥ 0` on that set a
classical solution of the conjugate heat equation, `t ↦ ∫ u_t v_t dg_t` is antitone on
`[a, b]`, provided K (`LocalViscosityPairing I M`). -/
theorem antitoneOn_integral_mul_of_isBarrierHeatSubsolutionOn (hK' : LocalViscosityPairing I M)
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0)
    (hbar : IsBarrierHeatSubsolutionOn g u a b)
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x) :
    AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t)) (Icc a b) :=
  hK'.antitoneOn hab hg hK huc hzero hbar.isViscosityHeatSubsolutionOn hv hv0

omit [I.Boundaryless] in
/-- **The pairing as an integral against `μ_t = v_t dg_t`.** At a time `t` where `u_t ≥ 0`, `u_t`
and `v_t` are continuous, `u_t` vanishes off a compact set `K` and `v_t ≥ 0` on `K`,
`∫ u_t dμ_t = ∫ u_t v_t dg_t` for `μ_t = (dg_t).withDensity v_t`, read in `[0, ∞]`. -/
theorem lintegral_withDensity_eq_ofReal_integral_mul (g : SmoothRiemannianMetric I M)
    {u v : M → ℝ} {K : Set M} (hK : IsCompact K) (hu : Continuous u) (hv : Continuous v)
    (hzero : ∀ x ∉ K, u x = 0) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x ∈ K, 0 ≤ v x) :
    ∫⁻ x, ENNReal.ofReal (u x) ∂(riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (v x)) =
      ENNReal.ofReal (∫ x, u x * v x ∂riemannianVolumeMeasure I M g) := by
  have := borelSpace_borelOf M
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hnn (x : M) : 0 ≤ u x * v x := by
    by_cases hx : x ∈ K
    · exact mul_nonneg (hu0 x) (hv0 x hx)
    · rw [hzero x hx, zero_mul]
  have hint : Integrable (fun x => u x * v x) (riemannianVolumeMeasure I M g) :=
    (hu.mul hv).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp only [Pi.mul_apply, hzero x hx, zero_mul])
  rw [lintegral_withDensity_eq_lintegral_mul _ hv.measurable.ennreal_ofReal
      hu.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hv0 x hx), mul_comm]
  · simp only [Pi.mul_apply, hzero x hx, ENNReal.ofReal_zero, mul_zero, zero_mul]

omit [I.Boundaryless] in
/-- **The chain of the Claim of Lemma 9.19 from a monotone pairing (C).** Let `u ≥ 0` and `v` be
continuous on `[a, b] × M`, `u` vanishing off a compact set `K`, `v ≥ 0` on `K`, and
`t ↦ ∫ u_t v_t dg_t` antitone on `[a, b]`. Write `μ_t = (dg_t).withDensity v_t`. For times
`s ≤ t` of `[a, b]`, measurable `A`, `B`, `u_s ≤ 1` vanishing off `A` and `u_t ≥ c` on `B`:
`c μ_t(B) ≤ ∫ u_t dμ_t ≤ ∫ u_s dμ_s ≤ μ_s(A)`. -/
theorem withDensity_chain_of_antitoneOn {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) (hu0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hv0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x)
    (hpair : AntitoneOn (fun t => ∫ x, u t x * v t x ∂riemannianVolumeMeasure I M (g t))
      (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ}
    (hu1 : ∀ x, u s x ≤ 1) (huA : ∀ x ∉ A, u s x = 0) (huB : ∀ x ∈ B, c ≤ u t x) :
    ENNReal.ofReal c * (riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) B ≤
      ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ∧
    ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ≤
      ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ∧
    ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ≤
      (riemannianVolumeMeasure I M (g s)).withDensity (fun x => ENNReal.ofReal (v s x)) A := by
  have hslice {w : ℝ → M → ℝ} (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc a b ×ˢ univ))
      {r : ℝ} (hr : r ∈ Icc a b) : Continuous (w r) := by
    rw [← continuousOn_univ]
    exact hw.comp (f := fun y : M => (r, y)) (by fun_prop) fun y _ => ⟨hr, mem_univ y⟩
  have hrepr {r : ℝ} (hr : r ∈ Icc a b) :=
    lintegral_withDensity_eq_ofReal_integral_mul (g r) hK (hslice huc hr) (hslice hvc hr)
      (hzero r hr) (hu0 r hr) (hv0 r hr)
  refine lintegral_ofReal_chain hA hB hu1 huA huB ?_
  rw [hrepr hs, hrepr ht]
  exact ENNReal.ofReal_le_ofReal (hpair hs ht hst)

/-- **The Claim of Lemma 9.19 for a smooth subsolution (P + C).** Under the hypotheses of
`antitoneOn_integral_mul_of_heatOperator_nonpos`, with `u ≥ 0` and `v ≥ 0` on `K` at all times
of `[a, b]`: for `s ≤ t` in `[a, b]`, measurable `A`, `B`, `u_s ≤ 1` vanishing off `A` and
`u_t ≥ c` on `B`, the measures `μ_r = (dg_r).withDensity v_r` satisfy
`c μ_t(B) ≤ ∫ u_t dμ_t ≤ ∫ u_s dμ_s ≤ μ_s(A)`. -/
theorem withDensity_chain_of_heatOperator_nonpos {g : ℝ → SmoothRiemannianMetric I M}
    {a b : ℝ} (hab : a ≤ b) (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M => u p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, heatOperator g u t x ≤ 0)
    (hu0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ}
    (hu1 : ∀ x, u s x ≤ 1) (huA : ∀ x ∉ A, u s x = 0) (huB : ∀ x ∈ B, c ≤ u t x) :
    ENNReal.ofReal c * (riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) B ≤
      ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ∧
    ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ≤
      ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ∧
    ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ≤
      (riemannianVolumeMeasure I M (g s)).withDensity (fun x => ENNReal.ofReal (v s x)) A :=
  withDensity_chain_of_antitoneOn hK huc hv.jointCont hzero hu0 hv0
    (antitoneOn_integral_mul_of_heatOperator_nonpos hab hg hK hu hus huc hzero hheat hv
      fun r hr x hx => hv0 r (Ioo_subset_Icc_self hr) x hx)
    hs ht hst hA hB hu1 huA huB

/-- **The Claim of Lemma 9.19 in the barrier sense (K + C).** Assume K
(`LocalViscosityPairing I M`). Let `g` be smooth on `[a, b]`, `u ≥ 0` continuous on `[a, b] × M`,
vanishing off a compact set `K` at all times of `[a, b]`, a heat subsolution in the barrier
sense, and `v` a classical solution of the conjugate heat equation on `[a, b]` with `v ≥ 0` on
`K`. For `s ≤ t` in `[a, b]`, measurable `A`, `B`, `u_s ≤ 1` vanishing off `A` and `u_t ≥ c` on
`B`, the measures `μ_r = (dg_r).withDensity v_r` satisfy
`c μ_t(B) ≤ ∫ u_t dμ_t ≤ ∫ u_s dμ_s ≤ μ_s(A)`. With `s = 0`, `A = B(x'(0), c₀)`,
`B = B(x'(t), c₁)` and `c = c₁` this is
`μ_0(B(x'(0), c₀)) ≥ ∫ u_0 dμ_0 ≥ ∫ u_t dμ_t ≥ c₁ μ_t(B(x'(t), c₁))`. -/
theorem withDensity_chain_of_isBarrierHeatSubsolutionOn (hK' : LocalViscosityPairing I M)
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {u v : ℝ → M → ℝ} {K : Set M} (hK : IsCompact K)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) (hu0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hbar : IsBarrierHeatSubsolutionOn g u a b)
    (hv : IsConjugateHeatOn g a b v) (hv0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ v t x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ}
    (hu1 : ∀ x, u s x ≤ 1) (huA : ∀ x ∉ A, u s x = 0) (huB : ∀ x ∈ B, c ≤ u t x) :
    ENNReal.ofReal c * (riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) B ≤
      ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ∧
    ∫⁻ x, ENNReal.ofReal (u t x) ∂(riemannianVolumeMeasure I M (g t)).withDensity
        (fun x => ENNReal.ofReal (v t x)) ≤
      ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ∧
    ∫⁻ x, ENNReal.ofReal (u s x) ∂(riemannianVolumeMeasure I M (g s)).withDensity
        (fun x => ENNReal.ofReal (v s x)) ≤
      (riemannianVolumeMeasure I M (g s)).withDensity (fun x => ENNReal.ofReal (v s x)) A :=
  withDensity_chain_of_antitoneOn hK huc hv.jointCont hzero hu0 hv0
    (antitoneOn_integral_mul_of_isBarrierHeatSubsolutionOn hK' hab hg hK huc hzero hbar hv hv0)
    hs ht hst hA hB hu1 huA huB

end RicciFlow.Analysis.Heat.Evolving
