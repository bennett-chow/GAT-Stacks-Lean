/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousExtension
import HarmonicMaps.Geometry.Riemannian.IsometricScalarExtension
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average

/-!
# Intrinsic scalar variation, distance and discrepancy of embedded AC curves

Constructed scalar extensions give intrinsic variation constants; smooth distance
approximants yield actual finite-distance control. Preconnectedness is retained
only in the distance/discrepancy units. The sliding interval estimate includes
both endpoints and gives the strict numerical short-pair criterion.
-/

section
section
noncomputable section
open Filter Function Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N]

/-- An intrinsic scalar differential bound gives AC composition, an actual
a.e. derivative bound, and variation on every ordered subinterval of an
embedded AC curve. All ambient extension and retraction data are constructed;
no composition AC, tangency, integrability of the derivative, or desired
variation estimate is assumed. -/
theorem IsRiemannianIsometricImmersion.scalar_ac_and_variation_le
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {L : ℝ≥0}
    (hdf : ∀ p (w : TangentSpace I p),
      |(show ℝ from mfderiv I 𝓘(ℝ) f p w)| ≤ (L : ℝ) * Real.sqrt (g.inner p w w))
    {U : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b) :
    AbsolutelyContinuousOnInterval (fun s => f (U s)) a b ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        |deriv (fun t => f (U t)) s| ≤ (L : ℝ) * ‖deriv (fun t => e (U t)) s‖) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        |f (U y) - f (U x)| ≤
          (L : ℝ) * ∫ s in x..y, ‖deriv (fun t => e (U t)) s‖ := by
  let : Nonempty N := ⟨U a⟩
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s => e (U s)
  obtain ⟨r, O, T, C, hO, heO, hr, hleft, hT, _hTc, _hTeq, hC0,
    hC, hvalues, hbound⟩ := he.exists_compact_scalar_extension hemb hf hdf
  let Cn : ℝ≥0 := ⟨C, hC0⟩
  have hLip : LipschitzWith Cn T := lipschitzWith_of_nnnorm_fderiv_le
    (hT.differentiable (by simp)) (fun z => hC z)
  have hfun : T ∘ u = (fun s => f (U s)) := funext fun s => hvalues (U s)
  have hfac : AbsolutelyContinuousOnInterval (fun s => f (U s)) a b := by
    rw [← hfun]
    exact hLip.comp_absolutelyContinuousOnInterval hu
  have hR : ContDiffOn ℝ 1 (e ∘ r) O :=
    (he.contMDiff.comp_contMDiffOn hr).contDiffOn.of_le (by simp)
  have hfixed := hu.ae_deriv_fixed_by_fderiv hab hO hR
    (fun s _ => heO (mem_range_self (U s)))
    (fun s _ => congrArg e (hleft (U s)))
  have hder : ∀ᵐ s ∂volume.restrict (Ioo a b),
      |deriv (fun t => f (U t)) s| ≤ (L : ℝ) * ‖deriv u s‖ := by
    filter_upwards [hfixed] with s hs
    have hd : deriv (fun t => f (U t)) s =
        fderiv ℝ T (u s) (deriv u s) := by
      rw [← hfun]
      exact ((hT.differentiable (by simp) (u s)).hasFDerivAt.comp_hasDerivAt s
        hs.1.hasDerivAt).deriv
    rw [hd]
    exact hbound (U s) (deriv u s) hs.2
  refine ⟨hfac, hder, ?_⟩
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hx hy
  have hscalar := hfac.mono hsub
  have hcurve := hu.mono hsub
  have hdercc : ∀ᵐ s ∂volume.restrict (Icc a b),
      |deriv (fun t => f (U t)) s| ≤ (L : ℝ) * ‖deriv u s‖ :=
    ae_restrict_of_ae_eq_of_ae_restrict (Ioo_ae_eq_Icc (μ := volume)) hder
  have hderxy : ∀ᵐ s ∂volume.restrict (Icc x y),
      ‖deriv (fun t => f (U t)) s‖ ≤ (L : ℝ) * ‖deriv u s‖ := by
    have hrestricted : ∀ᵐ s ∂volume.restrict (Icc x y),
        |deriv (fun t => f (U t)) s| ≤ (L : ℝ) * ‖deriv u s‖ :=
      ae_mono (Measure.restrict_mono_set volume
      (Icc_subset_Icc hx.1 hy.2)) hdercc
    exact hrestricted.mono fun s hs => by simpa only [Real.norm_eq_abs] using hs
  calc
    |f (U y) - f (U x)| = ‖∫ s in x..y, deriv (fun t => f (U t)) s‖ := by
      rw [hscalar.integral_deriv_eq_sub, Real.norm_eq_abs]
    _ ≤ ∫ s in x..y, ‖deriv (fun t => f (U t)) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hxy
    _ ≤ ∫ s in x..y, (L : ℝ) * ‖deriv u s‖ :=
      intervalIntegral.integral_mono_ae_restrict hxy
        hscalar.intervalIntegrable_deriv.norm
        (hcurve.intervalIntegrable_deriv_vector.norm.const_mul (L : ℝ)) hderxy
    _ = (L : ℝ) * ∫ s in x..y, ‖deriv u s‖ := intervalIntegral.integral_const_mul _ _

end DifferentialGeometry.Geometry
end

end
end

section
section
noncomputable section
open Filter Function Manifold MeasureTheory Set
open DifferentialGeometry
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [PreconnectedSpace N]

/-- The actual finite intrinsic distance between two original curve points
is bounded by the integral of the actual embedded AC speed, with constant
one. The proof constructs smooth intrinsic distance approximants; it assumes
no ambient Lipschitz bound for intrinsic distance or desired speed estimate. -/
theorem IsRiemannianIsometricImmersion.intrinsic_distance_le_integral_embedded_deriv
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {U : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    riemannianEDistOf g (U x) (U y) ≠ (⊤ : ℝ≥0∞) ∧
      (riemannianEDistOf g (U x) (U y)).toReal ≤
        ∫ s in x..y, ‖deriv (fun t => e (U t)) s‖ := by
  classical
  let : _root_.T2Space N := hemb.t2Space
  let : Nonempty N := ⟨U x⟩
  refine ⟨riemannianEDistOf_ne_top g (U x) (U y), ?_⟩
  let ρ (q : N) : ℝ := (riemannianEDistOf g (U x) q).toReal
  have hρLip : ∀ p q, edist (ρ p) (ρ q) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g p q := by
    intro p q
    simpa only [one_mul] using
      DifferentialGeometry.Geometry.Metric.riemannianDistance_toReal_lipschitz g (U x) p q
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have happ : ∀ j : ℕ, ∃ f : N → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ univ ∧
      (∀ q, |f q - ρ q| < ε j) ∧
      ∀ q (w : TangentSpace I q),
        |(show ℝ from mfderiv I 𝓘(ℝ) f q w)| ≤
          (1 + ε j) * Real.sqrt (g.inner q w w) := by
    intro j
    exact exists_contMDiff_approximation_of_lipschitz_hasCompactSupport
      (L := (1 : ℝ≥0)) g hρLip (HasCompactSupport.of_compactSpace ρ)
      isOpen_univ (subset_univ _) (hεpos j)
  choose f hf _hfc _hfsub herr hdf using happ
  let L (j : ℕ) : ℝ≥0 := ⟨1 + ε j, add_nonneg (by norm_num) (hεpos j).le⟩
  let A : ℝ := ∫ s in x..y, ‖deriv (fun t => e (U t)) s‖
  have hestimate (j : ℕ) : |f j (U y) - f j (U x)| ≤ (1 + ε j) * A :=
    (he.scalar_ac_and_variation_le hemb (hf j) (L := L j) (hdf j) hab hu).2.2
      x hx y hy hxy
  have hflim (q : N) : Tendsto (fun j => f j q) atTop (𝓝 (ρ q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun j => norm_nonneg (f j q - ρ q))
      (fun j => by simpa only [Real.norm_eq_abs] using (herr j q).le) hεlim
  have hleft : Tendsto (fun j => |f j (U y) - f j (U x)|) atTop
      (𝓝 ((riemannianEDistOf g (U x) (U y)).toReal)) := by
    simpa only [ρ, riemannianEDistOf_self, ENNReal.toReal_zero, sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg] using ((hflim (U y)).sub (hflim (U x))).abs
  have hright : Tendsto (fun j => (1 + ε j) * A) atTop (𝓝 A) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hεlim).mul_const A
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hestimate)

end DifferentialGeometry.Geometry
end

end
end

section
section
noncomputable section
open Filter Function Manifold MeasureTheory Set
open DifferentialGeometry.Analysis
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [PreconnectedSpace N]

/-- The actual intrinsic squared displacement is bounded by the interval
length times the actual embedded derivative energy between the two points.
Both orders of the endpoints, including equality, are allowed. -/
theorem IsRiemannianIsometricImmersion.intrinsic_distance_sq_le_embedded_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {U : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval (fun s => e (U s)) a b)
    (hdu : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc a b)))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (riemannianEDistOf g (U x) (U y)).toReal ^ 2 ≤
      |y - x| * ∫ s in uIcc x y, ‖deriv (fun t => e (U t)) s‖ ^ 2 := by
  have hordered {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      (riemannianEDistOf g (U x) (U y)).toReal ^ 2 ≤
        (y - x) * ∫ s in Icc x y, ‖deriv (fun t => e (U t)) s‖ ^ 2 := by
    have hspeed :=
      (he.intrinsic_distance_le_integral_embedded_deriv hemb hab hu hx hy hxy).2
    rw [intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc] at hspeed
    have hdxy : MemLp (deriv (fun s => e (U s))) 2 (volume.restrict (Icc x y)) :=
      hdu.mono_measure (Measure.restrict_mono_set volume (Icc_subset_Icc hx.1 hy.2))
    have hcs := integral_sq_le_measure_mul_integral_sq hdxy.norm
    have hmeasure : (volume.restrict (Icc x y)).real univ = y - x := by
      rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    rw [hmeasure] at hcs
    exact ((sq_le_sq₀ ENNReal.toReal_nonneg
      (integral_nonneg fun s => norm_nonneg (deriv (fun t => e (U t)) s))).2
        hspeed).trans hcs
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered hx hy hxy
  · have h := hordered hy hx hyx
    rw [riemannianEDistOf_comm g (U y) (U x)] at h
    rw [uIcc_of_ge hyx, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    exact h

private theorem intrinsic_displacement_sq_le_global_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {U : ℝ → N} {a b c ε s z : ℝ}
    (hu : AbsolutelyContinuousOnInterval (fun q => e (U q)) a b)
    (hdu : MemLp (deriv (fun q => e (U q))) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hac : a ≤ c) (hcb : c + ε ≤ b)
    (hs : s ∈ Icc c (c + ε)) (hz : z ∈ Icc c (c + ε)) :
    (riemannianEDistOf g (U s) (U z)).toReal ^ 2 ≤
      ε * ∫ q in Icc a b, ‖deriv (fun t => e (U t)) q‖ ^ 2 := by
  have hsub : Icc c (c + ε) ⊆ Icc a b := Icc_subset_Icc hac hcb
  have hab : a ≤ b := (hsub hs).1.trans (hsub hs).2
  have hlength : |z - s| ≤ ε := abs_le.mpr ⟨by linarith [hs.2, hz.1],
    by linarith [hs.1, hz.2]⟩
  have henergy : (∫ q in uIcc s z, ‖deriv (fun t => e (U t)) q‖ ^ 2) ≤
      ∫ q in Icc a b, ‖deriv (fun t => e (U t)) q‖ ^ 2 :=
    setIntegral_mono_set hdu.norm.integrable_sq
      (Eventually.of_forall fun q => sq_nonneg ‖deriv (fun t => e (U t)) q‖)
      (uIcc_subset_Icc (hsub hs) (hsub hz)).eventuallySubset
  exact (he.intrinsic_distance_sq_le_embedded_energy hemb hab hu hdu
    (hsub hs) (hsub hz)).trans
      (mul_le_mul hlength henergy (integral_nonneg fun q => sq_nonneg _) hε.le)

/-- A uniform intrinsic discrepancy bound for two actual embedded AC curves.
The energy and discrepancy are integrals of the original curves, and the
bound includes both endpoints of their closed parameter interval. No
intrinsic upper-gradient estimate or shortness conclusion is an input. -/
theorem IsRiemannianIsometricImmersion.intrinsic_discrepancy_sq_le_ac_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {U V : ℝ → N} {a b ε s : ℝ}
    (hu : AbsolutelyContinuousOnInterval (fun q => e (U q)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun q => e (V q)) a b)
    (hdu : MemLp (deriv (fun q => e (U q))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun q => e (V q))) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) (hs : s ∈ Icc a b) :
    (riemannianEDistOf g (U s) (V s)).toReal ^ 2 ≤
      4 * ε * ((∫ q in Icc a b, ‖deriv (fun t => e (U t)) q‖ ^ 2) +
        ∫ q in Icc a b, ‖deriv (fun t => e (V t)) q‖ ^ 2) +
      2 * ε⁻¹ * (∫ q in Icc a b, (riemannianEDistOf g (U q) (V q)).toReal ^ 2) := by
  let : _root_.T2Space N := hemb.t2Space
  let : PseudoMetricSpace N := g.toPseudoMetricSpace
  have hab : a ≤ b := hs.1.trans hs.2
  have huc : ContinuousOn (fun q => e (U q)) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hu.continuousOn
  have hvc : ContinuousOn (fun q => e (V q)) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hv.continuousOn
  have hU : ContinuousOn U (Icc a b) := hemb.continuousOn_iff.mpr huc
  have hV : ContinuousOn V (Icc a b) := hemb.continuousOn_iff.mpr hvc
  have hgap : ContinuousOn (fun q => (riemannianEDistOf g (U q) (V q)).toReal)
      (Icc a b) := by
    change ContinuousOn (fun q => dist (U q) (V q)) (Icc a b)
    exact continuous_dist.comp_continuousOn (hU.prodMk hV)
  have hdiff : IntegrableOn
      (fun q => (riemannianEDistOf g (U q) (V q)).toReal ^ 2) (Icc a b) :=
    (hgap.pow 2).integrableOn_compact isCompact_Icc
  let c : ℝ := min s (b - ε)
  have hac : a ≤ c := le_min hs.1 (by linarith)
  have hcb : c + ε ≤ b := by dsimp only [c]; linarith [min_le_right s (b - ε)]
  have hsc : s ∈ Icc c (c + ε) := by
    refine ⟨min_le_left _ _, ?_⟩
    dsimp only [c]
    rcases le_total s (b - ε) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [hs.2]
  have hsub : Icc c (c + ε) ⊆ Icc a b := Icc_subset_Icc hac hcb
  have hmeasure : volume (Icc c (c + ε)) = ENNReal.ofReal ε := by
    rw [Real.volume_Icc, add_sub_cancel_left]
  obtain ⟨z, hz, hzavg⟩ := exists_le_setAverage
    (μ := volume) (s := Icc c (c + ε))
    (by rw [hmeasure]; exact (ENNReal.ofReal_pos.mpr hε).ne')
    (by rw [hmeasure]; exact ENNReal.ofReal_ne_top)
    (hdiff.mono_set hsub)
  have hzsmall : (riemannianEDistOf g (U z) (V z)).toReal ^ 2 ≤
      ε⁻¹ * ∫ q in Icc a b, (riemannianEDistOf g (U q) (V q)).toReal ^ 2 := by
    rw [setAverage_eq, Measure.real, hmeasure, ENNReal.toReal_ofReal hε.le,
      smul_eq_mul] at hzavg
    refine hzavg.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le))
    exact setIntegral_mono_set hdiff
      (Eventually.of_forall fun q => sq_nonneg _) hsub.eventuallySubset
  have hUm := intrinsic_displacement_sq_le_global_energy he hemb hu hdu
    hε hac hcb hsc hz
  have hVm := intrinsic_displacement_sq_le_global_energy he hemb hv hdv
    hε hac hcb hsc hz
  let A : ℝ := (riemannianEDistOf g (U s) (U z)).toReal
  let B : ℝ := (riemannianEDistOf g (V s) (V z)).toReal
  let D : ℝ := (riemannianEDistOf g (U z) (V z)).toReal
  let d : ℝ := (riemannianEDistOf g (U s) (V s)).toReal
  have htri : d ≤ A + D + B := by
    have h₁ := riemannianEDistOf_toReal_triangle g (U s) (U z) (V s)
      (riemannianEDistOf_ne_top g _ _) (riemannianEDistOf_ne_top g _ _)
    have h₂ := riemannianEDistOf_toReal_triangle g (U z) (V z) (V s)
      (riemannianEDistOf_ne_top g _ _) (riemannianEDistOf_ne_top g _ _)
    rw [riemannianEDistOf_comm g (V z) (V s)] at h₂
    dsimp only [d, A, D, B]
    linarith
  have hsq : d ^ 2 ≤ 2 * D ^ 2 + 4 * (A ^ 2 + B ^ 2) := by
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    have hB : 0 ≤ B := ENNReal.toReal_nonneg
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have htriSq := (sq_le_sq₀ hd (by positivity : 0 ≤ A + D + B)).2 htri
    nlinarith only [htriSq, sq_nonneg (A - B), sq_nonneg (A + B - D)]
  dsimp only [d, A, B, D] at hsq
  nlinarith only [hsq, hUm, hVm, hzsmall]


/-- A strict bound on the actual derivative energy and actual intrinsic gap
integral puts every original pair in the prescribed intrinsic short-pair
set. Finiteness follows from the explicit preconnected target hypothesis. -/
theorem IsRiemannianIsometricImmersion.intrinsic_pairs_short_of_ac_energy
    {n : ℕ} {g : SmoothRiemannianMetric I N} {e : N → EuclideanSpace ℝ (Fin n)}
    (he : IsRiemannianIsometricImmersion g
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) e)
    (hemb : _root_.Topology.IsEmbedding e)
    {U V : ℝ → N} {a b ε ρ : ℝ}
    (hu : AbsolutelyContinuousOnInterval (fun q => e (U q)) a b)
    (hv : AbsolutelyContinuousOnInterval (fun q => e (V q)) a b)
    (hdu : MemLp (deriv (fun q => e (U q))) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv (fun q => e (V q))) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) (hρ : 0 < ρ)
    (hsmall : 4 * ε * ((∫ q in Icc a b, ‖deriv (fun t => e (U t)) q‖ ^ 2) +
        ∫ q in Icc a b, ‖deriv (fun t => e (V t)) q‖ ^ 2) +
      2 * ε⁻¹ * (∫ q in Icc a b, (riemannianEDistOf g (U q) (V q)).toReal ^ 2) <
        ρ ^ 2) :
    ∀ s ∈ Icc a b, riemannianEDistOf g (U s) (V s) < ENNReal.ofReal ρ := by
  intro s hs
  have hsq := (he.intrinsic_discrepancy_sq_le_ac_energy hemb hu hv hdu hdv
    hε hεab hs).trans_lt hsmall
  have hreal : (riemannianEDistOf g (U s) (V s)).toReal < ρ := by
    have hn : 0 ≤ (riemannianEDistOf g (U s) (V s)).toReal := ENNReal.toReal_nonneg
    nlinarith only [hsq, hρ, hn]
  apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g _ _)
    ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hρ.le] using hreal

end DifferentialGeometry.Geometry
end

end
end
