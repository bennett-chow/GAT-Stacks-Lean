/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyClosedCompactness
import RicciFlow.Bamler.Regularity.PointedEntropyStationary
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Compactness.Pointed.FlatCylinder
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-!
# Curvature vanishing on fixed original backward cylinders

Original-reference basepoint Nash convergence produces an actual complete
closed-slab limit along each subsequence. The same kernel's later-reference
BASEPOINT entropy follows by monotonicity, and its literal time shift supplies
the full-scale stationary equality case. Actual ambient terminal cylinders
then have uniformly vanishing curvature along the whole sequence.

This is the backward curvature part of the Theorem 10.3 strategy. It asserts
no original-reference spatial entropy, future-time estimate or uniform-delta
headline. The radius and curvature tolerance each have their own eventual
index; no geometric limit, curvature cap or noncollapse premise is supplied.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy RicciFlow.Pseudolocality.Compactness
open scoped ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Original basepoint entropy constructs the actual complete buffered
closed-slab limit and one Euclidean identification throughout the requested
closed past slab. The limit, its maps and the literal shifted kernel are
retained for further geometric consumers. No such object is assumed. -/
theorem exists_canonical_stationary_euclidean_past_limit
    (ρ q t : ℝ) (hρq : ρ < q) (hqt : q < t)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (_ : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier)
    (_ : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S j).base.metric D.carrier) :
    let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
      let : CompactSpace (X.obj j).M := hcompact j
      let : ConnectedSpace (X.obj j).M := hconn j
      intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
    ∀ (a b : ℝ), Icc a b ⊆ D.carrier → a ≤ ρ → t ≤ b →
      (∀ j, (S j).base.metric t = (X.obj j).metric) →
      Tendsto (fun j =>
        let : CompactSpace (X.obj j).M := hcompact j
        pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint)
        atTop (𝓝 0) →
      ∃ L : ClosedPointedFlowLimit X (fun j v => (S j).base.metric (v+t))
          (t-(ρ+q)/2) (by linarith),
        ∃ Phi : L.space.M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
          ∀ v ∈ Icc (-(t-q)) 0,
            Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow v := by
  intro K a b hcarrier haρ htb hterminal hN
  rename_i hS hregular
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  let q₀ := (ρ + q) / 2
  have hρq₀ : ρ < q₀ := by dsimp only [q₀]; linarith
  have hq₀q : q₀ < q := by dsimp only [q₀]; linarith
  have hq₀t : q₀ < t := hq₀q.trans hqt
  have hρt : ρ < t := hρq.trans hqt
  have hab : a < b := (haρ.trans_lt hρt).trans_le htb
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (S j).base.metric D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (S j).base.metric hinterval
      (hflow j).metric_local_extension
  have hKab (j : ℕ) : IsEvolvingHeatKernel (S j).family.metric a b (K j) :=
    hK j a b hab hcarrier
  have hg (j : ℕ) : MetricFamilyLocallySmoothOn (S j).family.metric a b :=
    (hflow j).metric_local_extension.mono hcarrier
  have hreg : Ioo a t ⊆ D.regular := by
    apply subset_trans _ hregular
    exact isOpen_Ioo.subset_interior_iff.mpr
      ((Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl htb)).trans hcarrier)
  have hcar : Icc a t ⊆ D.carrier := (Icc_subset_Icc le_rfl htb).trans hcarrier
  have hNlater : Tendsto (fun j => pointedNashEntropy (S j).family.metric (K j)
      q₀ t (X.obj j).basepoint) atTop (𝓝 0) := by
    have hnonpos (j : ℕ) : pointedNashEntropy (S j).family.metric (K j)
        q₀ t (X.obj j).basepoint ≤ 0 := by
      have hh := pointedNashEntropy_nonpos (S j) (hS j) (hKab j) (hg j)
        htb hreg hcar (τ := t - q₀)
        ⟨sub_pos.mpr hq₀t, sub_le_sub_left (haρ.trans hρq₀.le) t⟩ (X.obj j).basepoint
      simpa only [sub_sub_cancel] using hh
    have hcompare (j : ℕ) : pointedNashEntropy (S j).family.metric (K j)
        ρ t (X.obj j).basepoint ≤ pointedNashEntropy (S j).family.metric (K j)
          q₀ t (X.obj j).basepoint := by
      have hm := pointedNashEntropy_antitoneOn_scale (S j) (hS j) (hKab j) (hg j)
        htb hreg hcar (NeZero.pos _) (X.obj j).basepoint
      have hh := hm
        (show t - q₀ ∈ Ioc 0 (t - a) from
          ⟨sub_pos.mpr hq₀t, sub_le_sub_left (haρ.trans hρq₀.le) t⟩)
        (show t - ρ ∈ Ioc 0 (t - a) from
          ⟨sub_pos.mpr hρt, sub_le_sub_left haρ t⟩)
        (sub_le_sub_left hρq₀.le t)
      simpa only [sub_sub_cancel] using hh
    have hh := squeeze_zero (fun j => neg_nonneg.mpr (hnonpos j))
      (fun j => neg_le_neg (hcompare j))
      (by simpa only [neg_zero] using hN.neg)
    simpa only [neg_neg, neg_zero] using hh.neg
  obtain ⟨C, hlimit⟩ := exists_canonical_closed_pointed_flow_limit.{u, uE} (E := E)
  obtain ⟨_, hlimit⟩ := hlimit ρ q₀ t hρq₀ hq₀t
  let g : ∀ j, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X.obj j).M :=
    fun j v => (S j).base.metric (v + t)
  obtain ⟨L, hLC⟩ := hlimit X S hS hcompact hconn hinterval hregular hflow
    a b hcarrier haρ htb hterminal hN
  have hmap : MapsTo (fun v : ℝ => v + t) (Icc (-(t-q₀)) 0) D.carrier := by
    intro v hv
    exact hcarrier ⟨by linarith [hv.1, hρq₀], by linarith [hv.2]⟩
  have hshiftFlow (j : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (g j) (Icc (-(t-q₀)) 0) := by
    refine ⟨?_, ?_⟩
    · have hh := (hflow j).metric_local_extension.comp_affine 1 t
      simp only [one_mul] at hh
      exact hh.mono hmap
    · intro v hv x z w
      have he := (hflow j).equation (v + t) (hmap hv) x z w
      simpa only [g, Function.comp_def, id_eq, mul_one] using
        he.comp v ((hasDerivAt_id v).add_const t).hasDerivWithinAt hmap
  let Kshift : ∀ j, KernelFunction (X.obj j).M := fun j =>
    rescaledKernel (Module.finrank ℝ E) (K j) 1 t
  have hmetric (j : ℕ) :
      rescaledMetricFamily (S j).base.metric 1 zero_lt_one t = g j := by
    funext v
    apply SmoothRiemannianMetric.ext_inner
    intro x z w
    simp only [rescaledMetricFamily, scaleMetric_inner, div_one, one_mul, g, add_comm]
  have hshiftK (j : ℕ) : IsEvolvingHeatKernel (g j) (-(t-q₀)) 0 (Kshift j) := by
    have hh := (hK j).parabolic_rescale
      (hflow j).metric_local_extension 1 zero_lt_one t
    rw [hmetric] at hh
    apply hh (-(t-q₀)) 0 (neg_lt_zero.mpr (sub_pos.mpr hq₀t))
    intro v hv
    simpa only [Set.mem_preimage, div_one, add_comm] using hmap hv
  have hshiftN : Tendsto (fun j => pointedNashEntropy (g j) (Kshift j)
      (-(t-q₀)) 0 (X.obj j).basepoint) atTop (𝓝 0) := by
    have heq (j : ℕ) : pointedNashEntropy (g j) (Kshift j) (-(t-q₀)) 0
        (X.obj j).basepoint = pointedNashEntropy (S j).family.metric (K j)
          q₀ t (X.obj j).basepoint := by
      have hh := pointedNashEntropy_parabolic_rescale (hKab j)
        (haρ.trans hρq₀.le) hq₀t htb 1 zero_lt_one t (X.obj j).basepoint
      rw [SolutionOn.family_metric, hmetric] at hh
      simpa only [one_mul, sub_self, show q₀ - t = -(t-q₀) by ring, Kshift,
        SolutionOn.family_metric] using! hh
    simp_rw [heq]
    exact hNlater
  have hLCsq : ∀ v ∈ Icc (-(t-q₀)) 0, ∀ x : L.space.M,
      normSq0S (L.flow v) x 4 (metricRm04At (L.flow v) x) ≤ (C ρ q₀ t) ^ 2 := by
    intro v hv x
    exact RicciFlow.Geometry.Curvature.normSqRm_le_sq_of_curvDerivNorm_le
      (L.flow v) x (hLC v hv x)
  obtain ⟨Phi, hPhi⟩ := stationary_euclidean_of_original_nash_convergence_at_scale
    L hshiftFlow Kshift hshiftK hLCsq (sub_pos.mpr hqt)
    (show t-q < ((t-q)+(t-q₀))/2 by linarith)
    (show ((t-q)+(t-q₀))/2 < t-q₀ by linarith) le_rfl hshiftN
  exact ⟨L, Phi, hPhi⟩

/-- Original basepoint Nash entropy for the actual full-domain canonical
kernel forces whole-sequence curvature vanishing on every fixed CLOSED
terminal-ball cylinder strictly later than that original reference. Both
time faces and zero radius are retained. No limit, curvature, noncollapse,
propagated entropy, kernel or rigidity assertion is a premise. -/
theorem eventually_curvature_small_on_closed_cylinder_of_original_nash_convergence
    (ρ q t : ℝ) (hρq : ρ < q) (hqt : q < t)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (_ : ∀ j, IsSolutionOn (S j))
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier)
    (_ : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S j).base.metric D.carrier) :
    let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
      let : CompactSpace (X.obj j).M := hcompact j
      let : ConnectedSpace (X.obj j).M := hconn j
      intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
    ∀ (a b : ℝ), Icc a b ⊆ D.carrier → a ≤ ρ → t ≤ b →
      (∀ j, (S j).base.metric t = (X.obj j).metric) →
      Tendsto (fun j =>
        let : CompactSpace (X.obj j).M := hcompact j
        pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint)
        atTop (𝓝 0) →
      ∀ R η : ℝ, 0 ≤ R → 0 < η → ∀ᶠ j in atTop, ∀ v ∈ Icc q t,
        ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
          curvDerivNorm 0 ((S j).base.metric v) x < η := by
  intro K a b hcarrier haρ htb hterminal hN R η hR hη
  rename_i hS hregular
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  classical
  by_contra hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨L, Phi, hPhi⟩ := exists_canonical_stationary_euclidean_past_limit
    ρ q t hρq hqt (X.subseq φ) (fun j => S (φ j)) (fun j => hS (φ j))
    (fun j => hcompact (φ j)) (fun j => hconn (φ j)) hinterval hregular
    (fun j => hflow (φ j)) a b hcarrier haρ htb (fun j => hterminal (φ j))
    (by simpa only [PointedRiemannianSeq.subseq, K, Function.comp_def] using!
      hN.comp hφ.tendsto_atTop)
  have hzero (j : ℕ) : (S (φ j)).base.metric (0+t) = (X.obj (φ j)).metric := by
    simpa only [zero_add] using hterminal (φ j)
  have hsmall := L.eventually_curvature_small_on_terminal_cylinder_of_euclidean_model
    hzero (sub_pos.mpr hqt).le (show t-q ≤ t-(ρ+q)/2 by linarith) Phi hPhi hR hη
  obtain ⟨j, hj⟩ := hsmall.exists
  apply hbad (L.subseq j)
  intro v hv x hx
  have hx' : x ∈ riemannianClosedBallOf ((S (φ (L.subseq j))).base.metric (0+t))
      (X.obj (φ (L.subseq j))).basepoint R := by
    rw [hzero]
    exact hx
  have hh := hj (v-t) ⟨by linarith [hv.1], by linarith [hv.2]⟩ x hx'
  simpa only [sub_add_cancel, PointedRiemannianSeq.subseq] using! hh

end RicciFlow.Bamler.Regularity
