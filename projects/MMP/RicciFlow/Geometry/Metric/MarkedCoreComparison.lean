/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Order.Filter.Finite

/-!
# Upper distance comparison on regular compact cores

A one-sided locally uniform tensor trace controls fixed native C1 path lengths.
Precompact open restriction and a finite neighborhood cover upgrade this to
uniform comparison on every fixed compact regular core, without completeness.
-/
noncomputable section
open Set Filter Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric.MarkedCoreComparison
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem pointwise_upper
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (l : Filter ℝ)
    (htrace : ∀ L : Set M, IsCompact L → ∀ delta : ℝ, 0 < delta →
      ∀ᶠ t in l, ∀ p ∈ L, ∀ v : TangentSpace I p,
        (g t).inner p v v ≤ (1 + delta) ^ 2 * g0.inner p v v)
    (p q : M) (r : ℝ) (hr : 0 ≤ r)
    (hdist : riemannianEDistOf g0 p q = ENNReal.ofReal r)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ t in l, riemannianEDistOf (g t) p q ≤ ENNReal.ofReal (r + eta) := by
  have hlt : riemannianEDistOf g0 p q < ENNReal.ofReal (r + eta / 2) := by
    rw [hdist]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr (by constructor <;> linarith)
  rw [edistOf_iInf] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨gamma, hgamma, hlength⟩ := hlt
  let delta : ℝ := eta / (2 * (r + eta / 2 + 1))
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdelta_eq : delta * (2 * (r + eta / 2 + 1)) = eta := by
    dsimp [delta]
    field_simp
  have hbound : (1 + delta) * (r + eta / 2) ≤ r + eta := by
    nlinarith
  filter_upwards [htrace (range gamma) (isCompact_range gamma.continuous) delta hdelta] with t ht
  rw [edistOf_iInf]
  refine (iInf_le_of_le gamma (iInf_le_of_le hgamma ?_)).trans
    (ENNReal.ofReal_le_ofReal hbound)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + delta)]
  refine le_trans ?_ (mul_le_mul_right hlength.le _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro s
  have hquad := ht (gamma s) (mem_range_self s) (mfderiv% gamma s 1)
  have hsqrt : Real.sqrt ((g t).inner (gamma s) (mfderiv% gamma s 1) (mfderiv% gamma s 1)) ≤
      (1 + delta) * Real.sqrt (g0.inner (gamma s) (mfderiv% gamma s 1) (mfderiv% gamma s 1)) := by
    calc
      _ ≤ Real.sqrt ((1 + delta) ^ 2 *
          g0.inner (gamma s) (mfderiv% gamma s 1) (mfderiv% gamma s 1)) :=
        Real.sqrt_le_sqrt hquad
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + delta)] using
    ENNReal.ofReal_le_ofReal hsqrt

private theorem local_upper
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (l : Filter ℝ)
    (htrace : ∀ L : Set M, IsCompact L → ∀ delta : ℝ, 0 < delta →
      ∀ᶠ t in l, ∀ p ∈ L, ∀ v : TangentSpace I p,
        (g t).inner p v v ≤ (1 + delta) ^ 2 * g0.inner p v v)
    (p : M) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ W ∈ 𝓝 p, ∀ᶠ t in l, ∀ q ∈ W,
      riemannianEDistOf (g t) p q < ENNReal.ofReal epsilon ∧
      riemannianEDistOf g0 p q < ENNReal.ofReal epsilon := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨L, hL, hpL⟩ := exists_compact_mem_nhds p
  let U : TopologicalSpace.Opens M := ⟨interior L, isOpen_interior⟩
  let pU : U := ⟨p, mem_interior_iff_mem_nhds.mpr hpL⟩
  have hc : Continuous (fun q : U => riemannianEDistOf (g0.restrictOpen U) pU q) :=
    Geometry.Riemannian.continuous_riemannianEDist (g0.restrictOpen U) pU
  let V : Set U := {q | riemannianEDistOf (g0.restrictOpen U) pU q < ENNReal.ofReal (epsilon / 4)}
  have hVo : IsOpen V := isOpen_lt hc continuous_const
  have hpV : pU ∈ V := by
    change riemannianEDistOf (g0.restrictOpen U) pU pU < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let W : Set M := Subtype.val '' V
  have hWo : IsOpen W := U.isOpen.isOpenMap_subtype_val V hVo
  have hpW : p ∈ W := ⟨pU, hpV, rfl⟩
  refine ⟨W, hWo.mem_nhds hpW, ?_⟩
  filter_upwards [htrace L hL 1 (by norm_num)] with t ht
  intro q hq
  obtain ⟨qU, hqV, rfl⟩ := hq
  have hquad : ∀ x : U, ∀ v : TangentSpace I x,
      ((g t).restrictOpen U).inner x v v ≤ 4 * (g0.restrictOpen U).inner x v v := by
    intro x v
    simpa only [SmoothRiemannianMetric.restrictOpen_inner, one_add_one_eq_two,
      show (2 : ℝ) ^ 2 = 4 from by norm_num] using
      ht x (interior_subset x.property) v
  have hcomp := edistOf_le_of_quad (g0.restrictOpen U) ((g t).restrictOpen U)
    (by norm_num : (0 : ℝ) < 4) hquad pU qU
  rw [show Real.sqrt (4 : ℝ) = 2 from by norm_num] at hcomp
  have hsmall : riemannianEDistOf ((g t).restrictOpen U) pU qU ≤
      ENNReal.ofReal (epsilon / 2) := by
    refine hcomp.trans ((mul_le_mul_right (le_of_lt hqV) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  constructor
  · exact (riemannianEDistOf_le_restrictOpen (g t) U pU qU).trans hsmall |>.trans_lt
      (ENNReal.ofReal_lt_ofReal_iff'.mpr (by constructor <;> linarith))
  · exact (riemannianEDistOf_le_restrictOpen g0 U pU qU).trans_lt hqV |>.trans
      (ENNReal.ofReal_lt_ofReal_iff'.mpr (by constructor <;> linarith))

/-- Actual local tensor upper trace implies pointwise and uniform-on-compact
marked distance upper comparison on the possibly incomplete regular locus. -/
theorem upper_comparison_of_local_tensor_trace :
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H),
  ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
  ∀ (X Y : Type*) (i : M → X) (pi : X → Y) (D : MetricSpace Y),
  ∀ (b : ℝ), 0 < b →
  ∀ (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (d : ℝ → MetricSpace X),
  (∀ t ∈ Ioc 0 b, ∀ p q : M,
    ENNReal.ofReal ((d t).dist (i p) (i q)) ≤ riemannianEDistOf (g t) p q) →
  (∀ p q : M, ENNReal.ofReal (D.dist (pi (i p)) (pi (i q))) =
    riemannianEDistOf g0 p q) →
  (∀ L : Set M, IsCompact L → ∀ delta : ℝ, 0 < delta →
    ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ p ∈ L, ∀ v : TangentSpace I p,
      (g t).inner p v v ≤ (1 + delta) ^ 2 * g0.inner p v v) →
  (∀ p q : M, ∀ eta : ℝ, 0 < eta → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
    (d t).dist (i p) (i q) ≤ D.dist (pi (i p)) (pi (i q)) + eta) ∧
  (∀ K : Set M, IsCompact K → ∀ eta : ℝ, 0 < eta →
    ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ p ∈ K, ∀ q ∈ K,
      (d t).dist (i p) (i q) ≤ D.dist (pi (i p)) (pi (i q)) + eta)
 := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ X Y i pi D b _hb g0 g d hsource hD htrace
  have hpoint (p q : M) (eta : ℝ) (heta : 0 < eta) :
      ∀ᶠ t in 𝓝[Ioc 0 b] 0,
        (d t).dist (i p) (i q) ≤ D.dist (pi (i p)) (pi (i q)) + eta := by
    have hn : 0 ≤ D.dist (pi (i p)) (pi (i q)) := @dist_nonneg Y D.toPseudoMetricSpace _ _
    filter_upwards [self_mem_nhdsWithin,
      pointwise_upper g0 g (𝓝[Ioc 0 b] 0) htrace p q
        (D.dist (pi (i p)) (pi (i q))) hn (hD p q).symm eta heta] with t ht hupper
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp ((hsource t ht p q).trans hupper)
  refine ⟨hpoint, ?_⟩
  intro K hK eta heta
  have heighth : 0 < eta / 8 := by positivity
  choose W hW hWbound using fun p : M => local_upper g0 g (𝓝[Ioc 0 b] 0) htrace p
    (eta / 8) heighth
  obtain ⟨F, _hFK, hcover⟩ := hK.elim_nhds_subcover W (fun p _ => hW p)
  have hlocal : ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ p ∈ F, ∀ q ∈ W p,
      riemannianEDistOf (g t) p q < ENNReal.ofReal (eta / 8) ∧
      riemannianEDistOf g0 p q < ENNReal.ofReal (eta / 8) :=
    F.eventually_all.mpr (fun p _ => hWbound p)
  have hcenters : ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ p ∈ F, ∀ q ∈ F,
      (d t).dist (i p) (i q) ≤ D.dist (pi (i p)) (pi (i q)) + eta / 8 :=
    F.eventually_all.mpr (fun p _ => F.eventually_all.mpr (fun q _ => hpoint p q _ heighth))
  filter_upwards [self_mem_nhdsWithin, hlocal, hcenters] with t ht hnear hcenter
  intro p hp q hq
  obtain ⟨k, hkp⟩ := mem_iUnion.mp (hcover hp)
  obtain ⟨hk, hpW⟩ := mem_iUnion.mp hkp
  obtain ⟨l, hlq⟩ := mem_iUnion.mp (hcover hq)
  obtain ⟨hl, hqW⟩ := mem_iUnion.mp hlq
  have hkp' := hnear k hk p hpW
  have hlq' := hnear l hl q hqW
  have hdp : (d t).dist (i k) (i p) < eta / 8 :=
    (ENNReal.ofReal_lt_ofReal_iff heighth).mp ((hsource t ht k p).trans_lt hkp'.1)
  have hdq : (d t).dist (i l) (i q) < eta / 8 :=
    (ENNReal.ofReal_lt_ofReal_iff heighth).mp ((hsource t ht l q).trans_lt hlq'.1)
  have hDp : D.dist (pi (i k)) (pi (i p)) < eta / 8 :=
    (ENNReal.ofReal_lt_ofReal_iff heighth).mp (by rw [hD]; exact hkp'.2)
  have hDq : D.dist (pi (i l)) (pi (i q)) < eta / 8 :=
    (ENNReal.ofReal_lt_ofReal_iff heighth).mp (by rw [hD]; exact hlq'.2)
  have htri := (d t).dist_triangle (i p) (i k) (i q)
  have htri' := (d t).dist_triangle (i k) (i l) (i q)
  have hDtri := D.dist_triangle (pi (i k)) (pi (i p)) (pi (i l))
  have hDtri' := D.dist_triangle (pi (i p)) (pi (i q)) (pi (i l))
  rw [(d t).dist_comm (i p) (i k)] at htri
  rw [D.dist_comm (pi (i q)) (pi (i l))] at hDtri'
  have hkl := hcenter k hk l hl
  linarith

end DifferentialGeometry.Geometry.Metric.MarkedCoreComparison
