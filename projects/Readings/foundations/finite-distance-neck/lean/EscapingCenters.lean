/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedNeckLimit

/-!
# The line seen from distant points of an ancient three-dimensional κ-solution

At a distant mark, scale by its own scalar curvature. The original basepoint
escapes in these new units as well. The pointed compactness and triangle
comparison theorems then give one complete line through a limiting mark.
-/

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff ENNReal
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace RicciFlow.EscapingCenters

/-- In the Euclidean comparison triangle, the cosine at the observer uses
the angle at the fixed origin and the two side ratios drawn in the figure. -/
theorem observer_cosine {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlower : |a - b| ≤ c) (hupper : c ≤ a + b) :
    Real.cos (comparisonAngle a c b) =
      (a / b - Real.cos (comparisonAngle a b c)) / (c / b) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hlower
  rw [cos_comparisonAngle ha hc (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)]
  exact comparison_cosine_quotient_eq ha hb hc hlower hupper

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

private local instance flowTopology : TopologicalSpace F.M := F.topology
private local instance flowCharted : ChartedSpace H F.M := F.charted
private local instance flowSmooth : IsManifold I ∞ F.M := F.smooth
private local instance flowT2 : T2Space F.M := F.t2
private local instance flowSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Escape from a fixed origin is still escape after scaling each terminal
metric by the scalar curvature at its moving mark. -/
theorem escape_in_curvature_units {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (hdim : Module.finrank ℝ E = 3) (p : F.M) (x : ℕ → F.M)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I)
      (F.S.base.metric 0) p (x i)).toReal) atTop atTop) :
    Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop := by
  let hK := ancientKappaThree_toKLim F hF hdim
  let hQ (i : ℕ) := ancientKappa_scalar_pos F hF (le_refl 0) (x i)
  have hp := ancientKappa_scalar_pos F hF (le_refl 0) p
  let X := terminalCurvatureNormalizedFlowSeq F hK x hQ
  let _ : ConnectedSpace F.M := hF.connected
  apply tendsto_atTop.2
  intro B
  let A := max B 1
  obtain ⟨C, hC, hcontrol⟩ :=
    exists_normalized_bounded_distance_scalar_constant (I := I) hdim κ A
  let m := Real.sqrt (F.S.scalar 0 p / C)
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hp hC)
  filter_upwards [hescape (eventually_ge_atTop (A / m))] with i hi
  by_contra! hbad
  let g := F.S.base.metric 0
  let g' := scaleMetric (F.S.scalar 0 (x i)) (hQ i) g
  have hclose : (riemannianEDistOf (I := I) g' (x i) p).toReal ≤ A := by
    dsimp only [g', g]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      riemannianEDistOf_comm _ (x i) p]
    exact hbad.le.trans (le_max_left _ _)
  have hclose' : riemannianEDistOf (I := I) g' (x i) p ≤ ENNReal.ofReal A := by
    simpa only [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g' (x i) p)] using
      ENNReal.ofReal_le_ofReal hclose
  have hbound := hcontrol X.D (X.term i)
    (KLim.curvatureNormalizedFlow F hK 0 (F.S.scalar 0 (x i)) (hQ i)
      (by simpa only [hK.carrier_eq, mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)) (x i) rfl)
    (x i) (terminalCurvatureNormalizedFlowSeq_scalar_base F hK x hQ i) p (by
      change riemannianEDistOf (I := I) (scaleMetric (F.S.scalar 0 (x i)) (hQ i)
        (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))) (x i) p ≤ _
      simpa only [parabolicTime_zero] using hclose')
  change ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.scalar 0 p ≤ C at hbound
  rw [terminalCurvatureNormalizedFlowSeq_scalar, zero_div] at hbound
  have hratio : F.S.scalar 0 p / C ≤ F.S.scalar 0 (x i) := by
    apply (div_le_iff₀ hC).2
    have hmul := mul_le_mul_of_nonneg_left hbound (hQ i).le
    simpa only [← mul_assoc, mul_inv_cancel₀ (hQ i).ne', one_mul] using hmul
  have hscaled := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio)
    (ENNReal.toReal_nonneg : 0 ≤
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal))
  have hleft : A ≤ m *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal := by
    simpa only [mul_comm m] using (div_le_iff₀ hm).mp hi
  exact (not_lt_of_ge ((le_max_left B 1).trans (hleft.trans hscaled))) hbad

/-- A scalar-normalized pointed limit of an escaping sequence carries one
isometrically parametrized line through its mark at time zero. Both the
subsequence and the smooth comparison on compact spacetime sets are produced. -/
theorem escaping_marks_see_a_line
    (G : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {κ : ℝ}
    (hG : IsAncientKappaSolution κ G) (p : G.M) (x : ℕ → G.M)
    (hescape : Tendsto (fun i => (riemannianEDistOf
      (G.S.base.metric 0) p (x i)).toReal) atTop atTop) :
    let hK := ancientKappaThree_toKLim G hG (by simp [ThreeSpace])
    let hQ := fun i => ancientKappa_scalar_pos G hG (le_refl 0) (x i)
    let X := terminalCurvatureNormalizedFlowSeq G hK x hQ
    ∃ (L : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ Φ : PointedCGHMaps X (L.atTime 0) φ,
        IsAncientKappaSolution κ L ∧ PointedFlowScalarAtBase L 1 ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K → ∀ n : ℕ,
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn L.S.base.metric
              (fun t => (X.term (φ i)).S.base.metric t) (Φ.map i) K (Icc a b) n ε)) ∧
        ∃ γ : ℝ → L.M, γ 0 = L.basepoint ∧ ∀ s t : ℝ,
          riemannianEDistOf (L.S.base.metric 0) (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  intro hK hQ X
  have hterms (i : ℕ) : IsAncientKappaSolution κ (X.term i) :=
    isAncientKappaSolution_curvatureNormalizedFlow G hG 0 (G.S.scalar 0 (x i))
      (hQ i) (by simp) (x i) rfl
  obtain ⟨L, φ, hφ, Φ, hL, hbase, hKL, hconv, hcompare⟩ :=
    exists_ancientKappa_fixed_kappa_compactness (fun i => X.term i)
      hterms (terminalCurvatureNormalizedFlowSeq_scalar_base G hK x hQ)
  let maps : PointedCGHMaps X (L.atTime 0) φ := Φ
  obtain ⟨C, hcanonical⟩ := hconv 0 le_rfl
  have hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  have hscaled := escape_in_curvature_units G hG (by simp [ThreeSpace]) p x hescape
  refine ⟨L, φ, hφ, maps, hL, hbase, hcompare, ?_⟩
  exact exists_line_of_terminalCurvatureNormalizedFlowSeq_limit G hK p x hQ hescape
    hscaled hφ (maps.atTime (X := X) (L := L) (phi := φ) 0) C hreference
    (hKL.complete 0 (by simp)) hKL.connected

/-- On an ancient three-dimensional κ-solution diffeomorphic to Euclidean
space, a single metric ball contains every point without a strong ε-neck. -/
theorem strong_necks_outside_a_ball_of_euclidean
    (G : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {κ : ℝ}
    (hG : IsAncientKappaSolution κ G)
    (hEuclidean : Nonempty (G.M ≃ₘ⟮I3, 𝓡 3⟯ ThreeSpace))
    (p : G.M) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : G.M,
      B ≤ (riemannianEDistOf (G.S.base.metric 0) p y).toReal →
        ∃ mark : SpatialNeckSphere, Nonempty (StrongNeckWitness G.S mark y 0 ε) := by
  classical
  let d (y : G.M) := (riemannianEDistOf (G.S.base.metric 0) p y).toReal
  let P (y : G.M) := ∃ mark : SpatialNeckSphere, Nonempty (StrongNeckWitness G.S mark y 0 ε)
  by_contra hfailure
  have hpoints (n : ℕ) : ∃ y : G.M, (n : ℝ) + 1 ≤ d y ∧ ¬P y := by
    by_contra! hgood
    exact hfailure ⟨n + 1, by positivity, hgood⟩
  choose x hfar hbad using hpoints
  have hescape : Tendsto (fun i => d (x i)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro i
    exact (le_add_of_nonneg_right zero_le_one).trans (hfar i)
  have hscaled := escape_in_curvature_units G hG (by simp [ThreeSpace]) p x hescape
  let hQ (i : ℕ) := ancientKappa_scalar_pos G hG (le_refl 0) (x i)
  obtain ⟨L, φ, hφ, Φ, hL, hbase, hcmp, mark, e, hmarked, hmodel, hnecks⟩ :=
    exists_terminalNormalized_neckWitnesses_limit_of_diffeomorph_euclidean
      G hG hEuclidean p x hQ hescape hscaled
  obtain ⟨i, W, _⟩ := (hnecks ε 1 hε hε1 zero_lt_one).exists
  exact hbad (φ i) ⟨mark, ⟨W⟩⟩

end RicciFlow.EscapingCenters
end
