/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.PointedCurvatureLimit
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-!
# Global curvature and completeness of a given ancient pointed limit

The original pointed maps, both subsequences, and the actual ancient metric
are retained. A source curvature coefficient uniform over spatial radii
passes to the whole limit. This uniformity is essential for the subsequent
transfer of terminal completeness to earlier slices.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Geometry.Compactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I}
  {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
  (C : MetricConvergenceData F)
  (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
  (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
  (V : ℕ → Opens P.M) (N : ℕ → ℕ)
  (hV : ∀ k, (V k : Set P.M) =
    riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
  (W : ∀ (_ : ℕ) (i : ℕ), Opens (X.obj i).M)
  (h : ∀ k i, ℝ → SmoothRiemannianMetric I (W k i))
  (G : ℝ → SmoothRiemannianMetric I P.M)
  (φ : ∀ k i, N k ≤ i → V k → W k (f i))
  (hφ : ∀ k i (hi : N k ≤ i), IsLocalDiffeomorph I I ∞ (φ k i hi))
  (hmap : ∀ k i (hi : N k ≤ i) (z : V k),
    (φ k i hi z : (X.obj (f i)).M) = F.map i z)
  {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
  (hconv : ∀ k (A : Set (V k)), IsCompact A → ∀ ε : ℝ, 0 < ε →
    ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N k ≤ ψ i,
      ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn A 2
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < ε)

include hf hcanonical hcomplete hconn hV hmap hψ hconv

/-- A single convergent source curvature coefficient, independent of the
exhaustion radius, bounds the actual metric on the entire pointed limit.
The eventual source index may depend on the radius. -/
theorem curvature_bound_of_ancient_pointed_flow_convergence
    {T B : ℝ} (hT : 0 < T) {Bseq : ℕ → ℝ}
    (hB : Tendsto Bseq atTop (𝓝 B))
    (hbound : ∀ k, ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : W k i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric
        (X.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
          curvDerivNorm 0 (h k i t) x ≤ Bseq i) :
    ∀ t ∈ Icc (-T) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ B := by
  let : ConnectedSpace P.M := hconn
  intro t ht x
  have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max (2 * (riemannianEDistOf P.metric P.basepoint x).toReal) T)
  have hd : 2 * (riemannianEDistOf P.metric P.basepoint x).toReal < (k : ℝ) :=
    (le_max_left _ _).trans_lt hk
  have hTk : T ≤ ((k + 1 : ℕ) : ℝ) := by
    have hh := (le_max_right _ _).trans_lt hk
    push_cast
    linarith
  have hx : x ∈ V k := by
    change x ∈ (V k : Set P.M)
    rw [hV]
    apply (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr
    push_cast
    linarith
  have hc : ∀ A : Set (V k), IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-T) 0,
        metricDerivNormSupOn A 2
          (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < ε := by
    intro A hA ε hε
    obtain ⟨i0, hi0⟩ := hconv k A hA ε hε
    refine ⟨i0, fun i hi => ?_⟩
    obtain ⟨hNi, hb⟩ := hi0 i hi
    exact ⟨hNi, fun s hs => hb s ⟨by linarith [hs.1], hs.2⟩⟩
  have hb := curvature_bound_of_pointed_local_flow_convergence hf F C hcanonical
    hcomplete (hT.trans_le hTk) (V k) (hV k)
    (W k) (h k) (fun s => (G s).restrictOpen (V k)) (N k) (φ k) (hφ k)
    (hmap k) hψ hB hc (hbound k)
  simpa only [curvDerivNorm_restrictOpen] using hb t ht ⟨x, hx⟩

/-- Vanishing actual source curvature bounds force zero curvature on the
whole given limit throughout a fixed closed backward slab. This is a
curvature conclusion, not a Euclidean rigidity assertion. -/
theorem curvature_zero_of_ancient_pointed_flow_convergence
    {T : ℝ} (hT : 0 < T) {Bseq : ℕ → ℝ}
    (hB : Tendsto Bseq atTop (𝓝 0))
    (hbound : ∀ k, ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : W k i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric
        (X.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
          curvDerivNorm 0 (h k i t) x ≤ Bseq i) :
    ∀ t ∈ Icc (-T) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x = 0 := by
  have hb := curvature_bound_of_ancient_pointed_flow_convergence hf F C hcanonical
    hcomplete hconn V N hV W h G φ hφ hmap hψ hconv hT hB hbound
  exact fun t ht x => le_antisymm (hb t ht x) (Real.sqrt_nonneg _)

/-- Radius-independent source bounds on each closed time slab produce
global limit bounds and completeness of every earlier slice of the given
ancient Ricci flow. No new limit, maps or subsequences are extracted. -/
theorem curvature_bounds_and_complete_of_ancient_pointed_flow_convergence
    (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I) (M := P.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    (hbound : ∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k, ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : W k i,
        (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric
          (X.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
            curvDerivNorm 0 (h k i t) x ≤ B) :
    (∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc (-T) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ B) ∧
    (∀ t : ℝ, t ≤ 0 → RiemannianMetricComplete (G t)) := by
  have hlim : ∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc (-T) 0, ∀ x : P.M, curvDerivNorm 0 (G t) x ≤ B := by
    intro T hT
    obtain ⟨B, hB, hb⟩ := hbound T hT
    exact ⟨B, hB, curvature_bound_of_ancient_pointed_flow_convergence
      hf F C hcanonical hcomplete hconn V N hV W h G φ hφ hmap hψ hconv
      hT tendsto_const_nhds hb⟩
  refine ⟨hlim, ?_⟩
  intro t ht
  let T := max 1 (-t)
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨B, _, hb⟩ := hlim T hT
  apply complete_of_curvature_bound
    ({ base.metric := G } :
      SolutionOn (I := I) (M := P.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    hGsol (a := -T) (b := 0) (C := B ^ 2) (s := t) (t := 0)
    (fun _ hs => hs.2) (fun _ hs => hs.2) _ ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    (by
      change RiemannianMetricComplete (G 0)
      rw [hG0]
      exact ⟨hcomplete.complete⟩)
  · intro s hs x
    exact (Real.sqrt_le_iff.mp (hb s hs x)).2
  · exact ⟨by have hh : -t ≤ T := le_max_right _ _; linarith, ht⟩

end RicciFlow.Geometry.Compactness
