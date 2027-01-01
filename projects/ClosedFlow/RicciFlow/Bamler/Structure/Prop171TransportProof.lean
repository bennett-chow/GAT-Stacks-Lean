/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Cor172Chain
import RicciFlow.Bamler.Structure.AlmostStaticIntegral
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Topology.FiberBundle.Hausdorff

/-! # Proposition 17.1: closed unit sources to the canonical frame

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Def_static` and `Prop_reg_codim_4`
(Proposition 17.1, line 5984). This file proves `Prop171CanonicalTransportStatement n`.

* `isScaleNormalizedAlmostStatic_of_isAlmostStatic`: literal `(ε, r)`-staticity (printed
  scalar bound `∫ R dν ≤ ε`) gives scale-normalized `((n + 3) ε, r)`-staticity
  (`r² ∫ R dν ≤ (n + 3) ε`) for every `r > 0`. Only the Ricci energy is used: along the
  conjugate heat kernel `d/dt ∫ R dν_t = 2 ∫ |Ric|² dν_t`, some band time has
  `r⁴ ∫ |Ric|² dν ≤ (8/3) ε²`, there `(∫ R dν)² ≤ n ∫ |Ric|² dν` (Jensen and
  `R² ≤ n |Ric|²`), and later band times add at most `2 ε r⁻²`.
* `prop171CanonicalTransport`: a canonical datum is a closed unit source with kernel slab
  the window `[T - ε⁻¹ r², T]` (connected because the kernel is positive); apply
  `Prop171Statement` at tolerance `(n + 3) ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Static

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Shrinking the tolerance enlarges the window `[T - ε⁻¹ r², T]`. -/
private theorem splittingStart_anti' {T ε σ r : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    splittingStart T ε r ≤ splittingStart T σ r :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε hεσ) (sq_nonneg r)) T

/-- **Literal staticity gives scale-normalized staticity at `(n + 3) ε`**, at every radius.

*Source.* Bamler III, `Def_static` (scalar-mean and Ricci-energy conditions); the scalar
evolution `∂_t R = Δ R + 2 |Ric|²` (Chow--Lu--Ni, GSM 77, ch. 2), which along the
conjugate heat kernel gives `d/dt ∫ R dν_t = 2 ∫ |Ric|² dν_t`
(`integral_conjugate_ricciSq_integrable_and_eq`).

*Why true.* The Ricci energy `r² ∫_band ∫ |Ric|² dν dt ≤ ε` over a band of length
`(ε⁻¹ - ε) r²` gives a band time `t₀` with `r⁴ ∫ |Ric|² dν_{t₀} ≤ 2ε² / (1 - ε²)`, hence
`r² ∫ R dν_{t₀} ≤ (n + 1) ε`; monotonicity and the energy identity give
`r² ∫ R dν_t ≤ (n + 3) ε` on the whole band. The printed scalar bound is not used. -/
theorem isScaleNormalizedAlmostStatic_of_isAlmostStatic
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {T ε r : ℝ} {p : M}
    (hK : IsEvolvingHeatKernel S.base.metric (splittingStart T ε r) T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T ε r) T)
    (hflow : Ioo (splittingStart T ε r) T ⊆ J.regular)
    (h : IsAlmostStatic S K T ε r p) (hε : ε ≤ 1 / 2)
    (hC : ((Module.finrank ℝ E : ℝ) + 3) * ε < 1) :
    IsScaleNormalizedAlmostStatic S K T (((Module.finrank ℝ E : ℝ) + 3) * ε) r p := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε0 := h.epsilon_pos
  have hε1 := h.epsilon_lt_one
  have hr := h.radius_pos
  have hεδ : ε ≤ (n + 3) * ε := by nlinarith only [hε0, hn0]
  set u := splittingStart T ε r with hu_def
  set v := splittingEnd T ε r with hv_def
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) hε0 hε1 hr
  have hcarrier : Icc u v ⊆ J.carrier := (Icc_subset_Icc le_rfl hvT.le).trans h.time_domain
  let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  let G := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  have hFnn (t : ℝ) : 0 ≤ F t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have henergy := staticRicciEnergy_eq_ofReal_integral S hS hK hg hflow le_rfl le_rfl
    hcarrier hε0 hε1 hr p
  have hI : r ^ 2 * ∫ t in u..v, F t ≤ ε := by
    have hh := h.ricci_energy
    rw [henergy] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hε0.le).mp hh
  have hFi : IntervalIntegrable F volume u v :=
    (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK le_rfl huv.le hvT.le
      le_rfl hcarrier p).1
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hlen : v - u = (ε⁻¹ - ε) * r ^ 2 := by
    simp only [hu_def, hv_def, splittingStart, splittingEnd]; ring
  have hpos : 0 < (v - u) * r ^ 2 := mul_pos (sub_pos.mpr huv) hr2
  -- a band time with small Ricci energy
  obtain ⟨t₀, ht₀, hFt₀⟩ : ∃ t₀ ∈ Icc u v, F t₀ * ((v - u) * r ^ 2) ≤ 2 * ε := by
    by_contra hcon
    push Not at hcon
    have hlow : ∀ t ∈ Icc u v, 2 * ε / ((v - u) * r ^ 2) ≤ F t := fun t ht =>
      (div_le_iff₀ hpos).mpr (hcon t ht).le
    have hmono := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hFi hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    change (v - u) * (2 * ε / ((v - u) * r ^ 2)) ≤ ∫ s in u..v, F s at hmono
    have hvu : v - u ≠ 0 := (sub_pos.mpr huv).ne'
    have heq : (v - u) * (2 * ε / ((v - u) * r ^ 2)) * r ^ 2 = 2 * ε := by
      field_simp
    have hm2 := mul_le_mul_of_nonneg_right hmono hr2.le
    nlinarith only [hm2, heq, hI, hε0]
  -- Jensen and the trace inequality at `t₀`
  have hG0 : G t₀ ^ 2 ≤ n * F t₀ := by
    let _ : IsProbabilityMeasure (conjugateKernelMeasure S.base.metric K T p t₀) :=
      hK.isProbabilityMeasure_conjugate ht₀.1 (ht₀.2.trans hvT.le) le_rfl p
    have hRc := (metricScalar_smooth (S.base.metric t₀)).continuous
    have hAc : Continuous
        (fun x => normSq0S (S.base.metric t₀) x 2 (metricRicciAt (S.base.metric t₀) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t₀)
          (metricRicci (S.base.metric t₀))).continuous
    have hRi := hRc.integrable_of_hasCompactSupport
      (μ := conjugateKernelMeasure S.base.metric K T p t₀) (HasCompactSupport.of_compactSpace _)
    have hR2i := (hRc.pow 2).integrable_of_hasCompactSupport
      (μ := conjugateKernelMeasure S.base.metric K T p t₀) (HasCompactSupport.of_compactSpace _)
    have hAi := hAc.integrable_of_hasCompactSupport
      (μ := conjugateKernelMeasure S.base.metric K T p t₀) (HasCompactSupport.of_compactSpace _)
    have hJ := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuousOn_pow 2)
      isClosed_univ (ae_of_all _ fun _ => mem_univ _) hRi hR2i
    have hT : (∫ x, metricScalarAt (S.base.metric t₀) x ^ 2
        ∂conjugateKernelMeasure S.base.metric K T p t₀) ≤ n * F t₀ := by
      change _ ≤ n * ∫ x, normSq0S (S.base.metric t₀) x 2 (metricRicciAt (S.base.metric t₀) x)
        ∂conjugateKernelMeasure S.base.metric K T p t₀
      rw [← integral_const_mul]
      exact integral_mono hR2i (hAi.const_mul n)
        (fun x => scalar_sq_le_dim_mul_normSq_ricci (S.base.metric t₀) x)
    exact hJ.trans hT
  have hX : r ^ 4 * F t₀ * (1 - ε ^ 2) ≤ 2 * ε ^ 2 := by
    rw [hlen] at hFt₀
    have hh := mul_le_mul_of_nonneg_left hFt₀ hε0.le
    have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0.ne'
    have hexp : ε * (F t₀ * ((ε⁻¹ - ε) * r ^ 2 * r ^ 2)) =
        r ^ 4 * F t₀ * (ε * ε⁻¹ - ε ^ 2) := by ring
    rw [hexp, hinv] at hh
    linarith only [hh]
  have hX' : r ^ 4 * F t₀ * 3 ≤ 8 * ε ^ 2 := by
    have hF4 : 0 ≤ r ^ 4 * F t₀ := mul_nonneg (by positivity) (hFnn t₀)
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε, hε0]
    have hmul := mul_le_mul_of_nonneg_left hε2 hF4
    linarith only [hX, hmul]
  have hG0' : r ^ 2 * G t₀ ≤ (n + 1) * ε := by
    have hsq : (r ^ 2 * G t₀) ^ 2 ≤ ((n + 1) * ε) ^ 2 := by
      have h1 : (r ^ 2 * G t₀) ^ 2 ≤ n * (r ^ 4 * F t₀) := by
        have hh := mul_le_mul_of_nonneg_left hG0 (pow_nonneg hr.le 4)
        nlinarith only [hh]
      have h2 : n * (r ^ 4 * F t₀) * 3 ≤ n * (8 * ε ^ 2) := by
        nlinarith only [hX', hn0]
      nlinarith only [h1, h2, hn0, sq_nonneg (n - 1), sq_nonneg ε]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hδ := h.mono hεδ hC
  have hstart : splittingStart T ε r ≤ splittingStart T ((n + 3) * ε) r :=
    splittingStart_anti' hε0 hεδ
  have hend : splittingEnd T ((n + 3) * ε) r ≤ splittingEnd T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hεδ (sq_nonneg r)) T
  refine ⟨hδ.epsilon_pos, hC, hr, hδ.time_domain, hδ.ricci_energy, ?_, hδ.scalar_lower⟩
  intro t ht
  have htb : t ∈ Icc u v := ⟨hstart.trans ht.1, ht.2.trans hend⟩
  change r ^ 2 * G t ≤ (n + 3) * ε
  rcases le_total t t₀ with hle | hle
  · have hm := integral_conjugate_scalar_mono S hS hflow hg hK htb.1 hle
      (ht₀.2.trans hvT.le) le_rfl ((Icc_subset_Icc htb.1 ht₀.2).trans hcarrier) p
    have hm' := mul_le_mul_of_nonneg_left hm hr2.le
    change r ^ 2 * G t ≤ r ^ 2 * G t₀ at hm'
    nlinarith only [hm', hG0', hε0]
  · have hid := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK ht₀.1 hle
      (htb.2.trans hvT.le) le_rfl ((Icc_subset_Icc ht₀.1 htb.2).trans hcarrier) p).2
    have hsub : (∫ s in t₀..t, F s) ≤ ∫ s in u..v, F s :=
      intervalIntegral.integral_mono_interval ht₀.1 hle htb.2
        (ae_of_all _ fun s => hFnn s) hFi
    have hsub' := mul_le_mul_of_nonneg_left hsub hr2.le
    change 2 * (∫ s in t₀..t, F s) = G t - G t₀ at hid
    nlinarith only [hid, hsub', hI, hG0', hr2]

end Static

/-! ## The transport -/

/-- **`Prop171CanonicalTransportStatement n`, proved.** Closed-unit-source Proposition 17.1
over `ℝⁿ` gives the canonical-frame statement. For `ε ≤ min ε₀ (1/2) / (n + 3)` the canonical
datum, with kernel slab the window `[T - ε⁻¹ r², T]`, is a closed unit source (connected
because the kernel is positive); literal `(ε, r)`-staticity is scale-normalized
`((n + 3) ε, r)`-staticity (`isScaleNormalizedAlmostStatic_of_isAlmostStatic`), splitting is
monotone in the tolerance, and `ofReal (ε r) ≤ ofReal ((n + 3) ε r) ≤ r_Rm`. -/
theorem prop171CanonicalTransport (n : ℕ) : Prop171CanonicalTransportStatement.{u} n := by
  intro h Y
  obtain ⟨ε₀, hε₀, hh⟩ := h Y
  have hC3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCpos : (0 : ℝ) < (n : ℝ) + 3 := by linarith only [hC3]
  have hm0 : 0 < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  have hm2 : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨min ε₀ (1 / 2) / ((n : ℝ) + 3), ⟨div_pos hm0 hCpos, ?_⟩, ?_⟩
  · rw [div_lt_one hCpos]; linarith only [hm2, hC3]
  intro ε hε M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  have hε0 := hε.1
  have hCε : ((n : ℝ) + 3) * ε ≤ min ε₀ (1 / 2) := by
    have hh2 := (le_div_iff₀ hCpos).mp hε.2
    linarith only [hh2]
  have hεδ : ε ≤ ((n : ℝ) + 3) * ε := by nlinarith only [hε0, hC3]
  have hδ0 : 0 < ((n : ℝ) + 3) * ε := hε0.trans_le hεδ
  have hδε₀ : ((n : ℝ) + 3) * ε ≤ ε₀ := hCε.trans (min_le_left _ _)
  have hδ1 : ((n : ℝ) + 3) * ε < 1 := by linarith only [hCε, hm2]
  have hε1 : ε < 1 := hεδ.trans_lt hδ1
  have hεhalf : ε ≤ 1 / 2 := by linarith only [hεδ, hCε, hm2]
  obtain ⟨hae, heT⟩ := splitting_time_order (T := T) hε0 hε1 hr
  have hat : splittingStart T ε r < T := hae.trans heT
  have hKa := hK (splittingStart T ε r) T hat hwin
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hi hat hwin
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T ε r) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwin
  have hreg' : Ioo (splittingStart T ε r) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans hreg
  have : PreconnectedSpace M := hKa.preconnectedSpace hat
  have : ConnectedSpace M := { toPreconnectedSpace := this, toNonempty := ⟨p⟩ }
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M
      t2TangentBundle := FiberBundle.totalSpace_t2Space
      basepoint := p
      S := S
      isSolution := hS }
  let X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)) :=
    { domain := D
      data := F
      compact := inferInstanceAs (CompactSpace M)
      connected := inferInstanceAs (ConnectedSpace M)
      interval := hi
      regular := hreg
      kernel := K
      kernelStart := splittingStart T ε r
      time := T
      isKernel := hKa }
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    rw [finrank_euclideanSpace_fin]
  have hfrZ : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℤ) = n := by
    rw [finrank_euclideanSpace_fin]
  have hstart := splittingStart_anti' (r := r) (T := T) hε0 hεδ
  have hb := hh (((n : ℝ) + 3) * ε) ⟨hδ0, hδε₀⟩ X r hr hstart
    ((Icc_subset_Icc hstart le_rfl).trans hwin) hN ?_
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεδ hr.le)).trans hb
  rw [hfrZ]
  rcases halt with hs | ⟨hst, hs⟩
  · exact Or.inl (hs.mono hε0 hεδ)
  · refine Or.inr ⟨?_, hs.mono hε0 hεδ⟩
    have ht := isScaleNormalizedAlmostStatic_of_isAlmostStatic S hS hKa hg hreg' hst hεhalf
      (by rw [hfr]; exact hδ1)
    rw [hfr] at ht
    exact ht

end RicciFlow.Bamler.Structure
