/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicCutoffBudget
import HarmonicMaps.Geometry.Riemannian.CompactBall
import HarmonicMaps.Geometry.Riemannian.SeparatedCover
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# One finite physical cutoff cover in every supplied normal chart

Centers are selected once in the subset of the original unit ball being
covered. Actual radial cutoffs and their fixed smooth normalization then
define one physical family, before a retained chart is supplied. The local
overlap and first-derivative estimates are independent of the family's
total cardinality.
-/

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

open NormalCoordinates Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

open Classical in
/-- A subset of the original unit ball has a finite separated physical cutoff
cover with compact smooth weights, exact raw supports, and a common first
derivative budget in every supplied retained normal chart. The profile constant
precedes the metric and geometric scale; the same centers and weights precede
all chart choices. No cardinality of the entire family enters the estimate. -/
theorem exists_intrinsicRadialCutoff_finite_cover :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ},
        0 ≤ K → 0 < ι →
        (∀ y ∈ riemannianBallOf g p (3 / 2),
          ENNReal.ofReal ι ≤ framedInjRadius g y) →
        (∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) →
        let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
        ∀ (A : Set M), A ⊆ riemannianBallOf g p 1 →
        ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
        ∃ J : Finset M,
          (∀ i ∈ J, i ∈ A) ∧
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            ENNReal.ofReal (r / 5) < riemannianEDistOf g i j) ∧
          (∀ q ∈ A, ∃ i ∈ J, riemannianEDistOf g q i ≤ ENNReal.ofReal (r / 5)) ∧
          let β := fun i => intrinsicRadialCutoff g i ρ r
          let φ := smoothNormalize J β (1 / 1000) (1 / 100)
          (∀ i ∈ J, ContMDiff I 𝓘(ℝ) ∞ (φ i) ∧ HasCompactSupport (φ i) ∧
            tsupport (φ i) = tsupport (β i) ∧
            tsupport (φ i) ⊆ riemannianClosedBallOf g i (4 * r)) ∧
          (∀ i ∈ J, ∀ q, 0 ≤ φ i q) ∧
          (∀ q, ∑ i ∈ J, φ i q ≤ 1) ∧
          (∀ q, (∃ i ∈ J, q ∈ riemannianBallOf g i (3 * r)) →
            (fun y => ∑ i ∈ J, φ i y) =ᶠ[𝓝 q] (fun _ => 1)) ∧
          (∀ q ∈ A, (fun y => ∑ i ∈ J, φ i y) =ᶠ[𝓝 q] (fun _ => 1)) ∧
          (∀ q : M, ((J.filter (fun i => q ∈ tsupport (β i))).card : ℝ) ≤
            (42 : ℝ) ^ Module.finrank ℝ E) ∧
          ∀ b ∈ riemannianBallOf g p (3 / 2),
          ∀ F : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
            F.source = Metric.ball (0 : E) (2 * ρ) →
            F.toFun = framedExpMap g b →
            ∀ z ∈ F.source,
              r * (∑ i ∈ J, ‖fderiv ℝ (fun w => β i (F w)) z‖) ≤
                (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C ∧
              r * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (F w)) z‖) ≤
                200 * (161 / 160 : ℝ) * (42 : ℝ) ^ Module.finrank ℝ E * C := by
  classical
  obtain ⟨C, hC, hbudget⟩ :=
    exists_intrinsicRadialCutoff_normal_chart_budget (I := I) (M := M)
  refine ⟨C, hC, ?_⟩
  intro g p K ι hK hι hinj hsec
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ (A : Set M), A ⊆ riemannianBallOf g p 1 →
    ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → _
  intro A hA r hr hrρ
  have hc : IsCompact (riemannianClosedBallOf g p 1) :=
    isCompact_riemannianClosedBallOf_of_uniform_normal_window g p hK hι hinj hsec
      (by norm_num) (by norm_num)
  have hAc : A ⊆ riemannianClosedBallOf g p 1 := by
    intro q hq
    exact (show riemannianEDistOf g p q < ENNReal.ofReal 1 from hA hq).le
  have hnet : ∃ J : Finset M,
      (∀ i ∈ J, i ∈ A) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ENNReal.ofReal (r / 5) < riemannianEDistOf g i j) ∧
      (∀ q ∈ A, ∃ i ∈ J, riemannianEDistOf g q i ≤ ENNReal.ofReal (r / 5)) := by
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let : RegularSpace M := inferInstance
    exact exists_finset_separated_riemannian_cover_of_isCompact g hc hAc (by positivity)
  obtain ⟨J, hJA, hsep, hcover⟩ := hnet
  have hJ1 (i : M) (hi : i ∈ J) : i ∈ riemannianBallOf g p 1 := hA (hJA i hi)
  have hJ3 (i : M) (hi : i ∈ J) : i ∈ riemannianBallOf g p (3 / 2) :=
    (hJ1 i hi).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨hsmooth, hnonneg, hsum, hfull⟩ :=
    intrinsicRadialCutoff_finite_subpartition g p hK hι hinj hsec r hr hrρ J id hJ3
  refine ⟨J, hJA, hsep, hcover, hsmooth, hnonneg, hsum, hfull, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := hcover q hq
    apply hfull q
    refine ⟨i, hi, ?_⟩
    change riemannianEDistOf g i q < ENNReal.ofReal (3 * r)
    rw [riemannianEDistOf_comm g i q]
    exact hqi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r)).mpr
      (by linarith : r / 5 < 3 * r))
  · intro q
    exact intrinsicRadialCutoff_overlap_le g p hK hι hinj hsec r hr hrρ J id hJ1 hsep q
  · intro b hb F hsrc hF z hz
    exact hbudget g p hK hι hinj hsec r hr hrρ J id hJ1 hsep b hb F hsrc hF z hz

end DifferentialGeometry.Geometry.Riemannian

end
