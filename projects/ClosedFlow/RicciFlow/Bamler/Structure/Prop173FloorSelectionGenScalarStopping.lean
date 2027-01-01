/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScaleStatic
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScalarStoppingUnit
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.OriginalRowUnitRescaling
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling

/-! # Rescaled unit staticity for `k = n - 2` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A_b` (line 6774ff.). This file
proves `SplitScaleStaticScalarStoppingStatementGen E n` of
`Prop173FloorSelectionGenScaleStatic` (`splitScaleStaticScalarStoppingGen`), the
`k`-coordinate form of the rescaling half of `passingScaleStatic`.

Rescale parabolically by `c = r⁻²` at the pole. The top prefix Jacobian
`splitPrefixJacobianGen X y (Fin.last k)` is the Gram Jacobian `|ω_k(y)|`; the rescaled
`B(y - y(x))` has Gram Jacobian `|det B| |ω_k(y)|` at the corresponding physical time, and
`|R|` scales by `c⁻¹`, so the physical scalar stopping inequality becomes the unit one. The
row's `δ`-staticity gives the unit scalar floor. The unit lemma
`exists_unit_static_tolerance_of_gram_scalar_stopping` gives literal `(ε, 1)`-staticity of the
rescaled flow, which is scale-normalized `(ε, r)`-staticity of the original
(`isScaleNormalizedAlmostStatic_one_iff`, `isScaleNormalizedAlmostStatic_rescaled_iff`).

The scalar-square constant of the dimension-`n` unit lemma is `n (n/ε + ε) / 2`
(`= n²/(2ε) + nε/2`); it agrees with the dimension-four `8/ε + 2ε` only at `n = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The top prefix Jacobian is the Gram Jacobian of all `k` coordinates. -/
private theorem splitPrefixJacobianGen_last_eq {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (v : ℝ) (z : X.data.M) :
    splitPrefixJacobianGen X y (Fin.last k) v z =
      scalarStoppingGramJacobian X.data.S.base.metric y v z :=
  rfl

set_option maxHeartbeats 800000 in
-- The full rescaling at the pole, with both windows and the unit lemma.
/-- **Rescaled unit staticity for `k = n - 2` coordinates.** The scalar stopping inequality at
the physical scale `r` with factor `(ε² / 4) r⁻²` gives scale-normalized `(ε, r)`-staticity. -/
theorem splitScaleStaticScalarStoppingGen (n : ℕ) :
    SplitScaleStaticScalarStoppingStatementGen.{u} E n := by
  intro hdim hn2 ε hε
  have hn : 0 < n := by omega
  obtain ⟨δu, hδu, hunit⟩ :=
    exists_unit_static_tolerance_of_gram_scalar_stopping.{uE, uE, u} n (n - 2) hn hε
  let η₀ := min δu (ε / 2)
  refine ⟨η₀, lt_min hδu (half_pos hε.1), ?_⟩
  intro η hη
  have hη0 : 0 < η := hη.1
  have hηu : η ≤ δu := hη.2.trans (min_le_left _ _)
  have hηε : η ≤ ε / 2 := hη.2.trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith only [hηε, hε.2]
  have hηinv : ε⁻¹ ≤ η⁻¹ := inv_anti₀ hη0 (by linarith only [hηε, hη0])
  have hηinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1.le
  have hMpos : 0 < 2 + η⁻¹ := by linarith only [hηinv1]
  let δ₀ := min (min (1 / 512) ε) (2 + η⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min (by norm_num) hε.1) (inv_pos.mpr hMpos), ?_⟩
  intro X htime δ hδ ha hJ hstatic y hy t ht q r hr B hBl hBd hw hphys
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; omega⟩
  let g := X.data.S.base.metric
  have hδ512 : δ ≤ 1 / 512 := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδM : δ ≤ (2 + η⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  have hδinv : 2 + η⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδM
  have hinv512 : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hr2le : r ^ 2 ≤ 1 / 100 := by nlinarith only [hr.1, hr.2]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hJX : Icc X.kernelStart X.time ⊆ X.domain.regular := by rw [htime]; exact hJ
  have hgX : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJX
  let M2 := ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
    splitPrefixJacobianGen X y (Fin.last (n - 2)) v x ∂conjugateKernelMeasure g X.kernel t q v
  have hM2 : 0 ≤ M2 := intervalIntegral.integral_nonneg (by linarith only [hr2])
    (fun v _ => integral_nonneg (fun x => Real.sqrt_nonneg _))
  -- unit scale at the pole
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcr : c * r ^ 2 = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hr2.ne'
  have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hJ ⟨by linarith only [haδ, hinv512, ht.1], ht0⟩)
  have hstartη : X.kernelStart ≤ t - r ^ 2 / η := by
    have hh : r ^ 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hη0.le) (by linarith only [hr2le])
    linarith only [haδ, hδinv, ht.1, hh]
  have hregη : Icc (t - r ^ 2 / η) t ⊆ X.domain.regular := fun v hv =>
    hJ ⟨hstartη.trans hv.1, hv.2.trans ht0⟩
  obtain ⟨hS', hK', hg', hflow', hcar'⟩ := X.unitRescaling_contract hη0 hr0 hc hcr htcar
    hstartη (by rw [htime]; exact ht0) hregη hgX
  let w := splittingLinearAction B (poleShiftedCoordinates y t q)
  have hwu := hw.unitRescaled hc hr0 hcr ⟨hη0, hη1⟩ hr0
  rw [div_self hr0.ne'] at hwu
  -- physical times of the unit windows
  have hphysJ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (-ε / 2)) :
      t + s / c ∈ Icc (splittingStart t η r) (splittingEnd t η r) ∧
      t + s / c ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    rw [div_eq_mul_inv, hcinv]
    have h1 : -r ^ 2 ≤ s * r ^ 2 := by nlinarith only [hs.1, hr2]
    have h2 : s * r ^ 2 ≤ -ε / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hs.2 hr2.le
    have h3 : η⁻¹ * r ^ 2 ≥ r ^ 2 := by nlinarith only [hηinv1, hr2]
    have h4 : η * r ^ 2 ≤ ε / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hηε hr2.le
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    refine ⟨⟨by linarith only [h1, h3], by linarith only [h2, h4]⟩,
      ⟨by linarith only [h1, hr2le, ht.1, hinv512], ?_⟩⟩
    have : 0 < ε / 2 * r ^ 2 := mul_pos (half_pos hε.1) hr2
    linarith only [h2, this, ht.2, hδ512]
  have hback (s : ℝ) : c * (t + s / c - t) = s := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have hμ (s : ℝ) : conjugateKernelMeasure (rescaledMetricFamily g c hc t)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s =
      conjugateKernelMeasure g X.kernel t q (t + s / c) := by
    have h := conjugateKernelMeasure_rescaled g X.kernel hc t t (t + s / c) q
    rwa [hback, sub_self, mul_zero] at h
  have hJac (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (-ε / 2)) (x : X.data.M) :
      scalarStoppingGramJacobian (rescaledMetricFamily g c hc t)
        (rescaledSplittingCoordinates c t w) s x =
      |B.det| * splitPrefixJacobianGen X y (Fin.last (n - 2)) (t + s / c) x := by
    obtain ⟨hsw, hsy⟩ := hphysJ s hs
    rw [scalarStoppingGramJacobian_rescaled g w hc t s x
      (fun i => (splitting_component_contMDiff (hw.smooth i) hsw).mdifferentiableAt
        (by simp)), splitPrefixJacobianGen_last_eq]
    exact scalarStoppingGramJacobian_centered_lowerTriangular g y B hBl
      (fun j => y j t q) (t + s / c) x
      (fun j => (splitting_component_contMDiff (hy.smooth j) hsy).mdifferentiableAt
        (by simp))
  have hscalar (s : ℝ) (x : X.data.M) :
      metricScalarAt (rescaledMetricFamily g c hc t s) x =
        c⁻¹ * metricScalarAt (g (t + s / c)) x :=
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric c hc _ x
  -- change of variables on a unit window
  have hcov (F G : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
      (h : ∀ s ∈ Icc a b, G s = F (t + s / c)) :
      (∫ s in a..b, G s) = c * ∫ u in (t + a / c)..(t + b / c), F u := by
    rw [intervalIntegral.integral_congr (g := fun s => F (t + s / c))
      (fun s hs => h s (by rwa [uIcc_of_le hab] at hs)),
      intervalIntegral.integral_comp_add_div (f := F) hc.ne' t, smul_eq_mul]
  have hend (a : ℝ) : t + a / c = t + a * r ^ 2 := by rw [div_eq_mul_inv, hcinv]
  -- the unit scalar floor
  have hlower : ∀ s ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1), ∀ x,
      -ε ≤ metricScalarAt ((parabolicSolution X.data.S t c hc htcar).base.metric s) x := by
    intro s hs x
    change -ε ≤ metricScalarAt (rescaledMetricFamily g c hc t s) x
    rw [hscalar, hcinv]
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hs
    have hu : t + s / c ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      rw [htime, div_eq_mul_inv, hcinv]
      have h1 : -ε⁻¹ * r ^ 2 ≤ s * r ^ 2 := mul_le_mul_of_nonneg_right hs.1 hr2.le
      have h2 : s * r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2, hε.1]) hr2.le
      have h3 : ε⁻¹ * r ^ 2 ≤ ε⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr hε.1.le) (by linarith only [hr2le])
      simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
      constructor <;> linarith only [h1, h2, h3, hηinv, hδinv, ht.1, ht.2, hδ512]
    have hR := hstatic.scalar_lower _ hu x
    simp only [inv_one, one_pow, mul_one] at hR
    nlinarith only [hR, hr2, hr2le, hδε, hδ.1]
  -- the unit scalar stopping integral
  let I := ∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ x,
    |metricScalarAt (g v) x| * splitPrefixJacobianGen X y (Fin.last (n - 2)) v x
      ∂conjugateKernelMeasure g X.kernel t q v
  have hLHS : (∫ s in (-ε)..(-ε / 2), ∫ x,
      |metricScalarAt (rescaledMetricFamily g c hc t s) x| *
        scalarStoppingGramJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) = |B.det| * I := by
    refine (hcov (fun u => (c⁻¹ * |B.det|) * ∫ x,
      |metricScalarAt (g u) x| * splitPrefixJacobianGen X y (Fin.last (n - 2)) u x
        ∂conjugateKernelMeasure g X.kernel t q u) _ (-ε) (-ε / 2)
        (by linarith only [hε.1]) ?_).trans ?_
    · intro s hs
      have hs' : s ∈ Icc (-1 : ℝ) (-ε / 2) := ⟨by linarith only [hs.1, hε.2], hs.2⟩
      rw [hμ s, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hJac s hs' x, hscalar, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      ring
    · rw [intervalIntegral.integral_const_mul, hend, hend,
        show t + -ε * r ^ 2 = t - ε * r ^ 2 by ring,
        show t + -ε / 2 * r ^ 2 = t - ε * r ^ 2 / 2 by ring, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_mul]
  have hRHS : (∫ s in (-1 : ℝ)..(-1 / 2), ∫ x,
        scalarStoppingGramJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) =
      c * (|B.det| * M2) := by
    refine (hcov (fun u => |B.det| * ∫ x, splitPrefixJacobianGen X y (Fin.last (n - 2)) u x
        ∂conjugateKernelMeasure g X.kernel t q u) _ (-1) (-1 / 2) (by norm_num) ?_).trans ?_
    · intro s hs
      have hs' : s ∈ Icc (-1 : ℝ) (-ε / 2) :=
        ⟨hs.1, hs.2.trans (by linarith only [hε.2])⟩
      rw [hμ s, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hJac s hs' x]
    · rw [intervalIntegral.integral_const_mul, hend, hend,
        show t + -1 * r ^ 2 = t - r ^ 2 by ring,
        show t + -1 / 2 * r ^ 2 = t - r ^ 2 / 2 by ring]
  have hstop : (∫ s in (-ε)..(-ε / 2), ∫ x,
      |metricScalarAt (rescaledMetricFamily g c hc t s) x| *
        scalarStoppingGramJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤
      (ε ^ 2 / 4) * (∫ s in (-1 : ℝ)..(-1 / 2), ∫ x,
        scalarStoppingGramJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) := by
    rw [hLHS, hRHS]
    have hI : I ≤ (ε ^ 2 / 4) * c * M2 := by
      have hh : I ≤ (ε ^ 2 / 4) * (r ^ 2)⁻¹ * M2 := hphys
      rwa [← hcdef] at hh
    have hd : 0 ≤ |B.det| := abs_nonneg _
    calc |B.det| * I ≤ |B.det| * ((ε ^ 2 / 4) * c * M2) := mul_le_mul_of_nonneg_left hI hd
      _ = (ε ^ 2 / 4) * (c * (|B.det| * M2)) := by ring
  -- unit staticity and transport back to scale `r`
  have hAS := hunit hdim (parabolicSolution X.data.S t c hc htcar) hS' hK' hg' hflow' hcar'
    le_rfl q ⟨hη0, hηu⟩ (by simp only [splittingStart, one_pow, mul_one, zero_sub]; rfl)
    (rescaledSplittingCoordinates c t w) hwu hlower hstop
  have h1 := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mpr hAS
  have h2 := isScaleNormalizedAlmostStatic_rescaled_iff X.data.S X.kernel t ε r q hc t htcar
  rw [sub_self, mul_zero, sqrt_unitScale_mul hr0 hcr, div_self hr0.ne'] at h2
  exact h2.mp h1

end RicciFlow.Bamler.Structure
