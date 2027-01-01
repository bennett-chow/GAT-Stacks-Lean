/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CurvatureJet

/-! # Coordinate continuity of the invariant Riemann curvature norm in the metric two-jet -/

noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open Analysis Geometry.Curvature Geometry.Operator Tensor.Coordinates Tensor0SBundle
  Integral.DivergenceTheorem

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lowered Riemann tensor in the ordered four coordinate slots of a metric two-jet. -/
def metricJetRmComponent (b : Fin d → E) (J : MatJet E d) (v : Fin 4 → Fin d) :=
  ∑ i, J.1 (v 3) i * jetRiemann b J (v 2) (v 0) (v 1) i

/-- Complete contraction of the curvature tensor with itself in a general basis. -/
def metricJetCurvatureNorm (b : Fin d → E) (J : MatJet E d) :=
  Real.sqrt (∑ v : Fin 4 → Fin d, ∑ w : Fin 4 → Fin d,
    (∏ a, (Matrix.of J.1)⁻¹ (v a) (w a)) * metricJetRmComponent b J v *
      metricJetRmComponent b J w)

theorem tendsto_metricJetCurvatureNorm_of_entries {X : Type*} {l : Filter X}
    (b : Fin d → E) (J : X → MatJet E d) (P : MatJet E d)
    (hq : ∀ i j, Tendsto (fun x => (J x).1 i j) l (𝓝 (P.1 i j)))
    (hi : ∀ i j, Tendsto (fun x => (Matrix.of (J x).1)⁻¹ i j) l (𝓝 ((Matrix.of P.1)⁻¹ i j)))
    (h1 : ∀ a i j, Tendsto (fun x => (J x).2.1 (b a) i j) l (𝓝 (P.2.1 (b a) i j)))
    (h2 : ∀ a c i j, Tendsto (fun x => (J x).2.2 (b a) (b c) i j) l
      (𝓝 (P.2.2 (b a) (b c) i j))) :
    Tendsto (fun x => metricJetCurvatureNorm b (J x)) l (𝓝 (metricJetCurvatureNorm b P)) := by
  have hΓ i j k : Tendsto (fun x => jetChristoffel b (J x) i j k) l
      (𝓝 (jetChristoffel b P i j k)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ =>
      (hi k t).mul (((h1 i t j).add (h1 j t i)).sub (h1 t i j)))
  have hD a i j k : Tendsto (fun x => jetChristoffelDeriv b (J x) a i j k) l
      (𝓝 (jetChristoffelDeriv b P a i j k)) := by
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro t _
    exact (((tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      ((hi k u).mul (hi v t)).mul (h1 a u v)).neg).mul
        (((h1 i t j).add (h1 j t i)).sub (h1 t i j))).add
          ((hi k t).mul (((h2 a i t j).add (h2 a j t i)).sub (h2 a t i j)))
  have hR i j k t : Tendsto (fun x => jetRiemann b (J x) i j k t) l (𝓝 (jetRiemann b P i j k t)) :=
    ((hD j i k t).sub (hD k i j t)).add (tendsto_finsetSum _ fun a _ =>
      ((hΓ j a t).mul (hΓ i k a)).sub ((hΓ k a t).mul (hΓ i j a)))
  have hT (v : Fin 4 → Fin d) : Tendsto (fun x => metricJetRmComponent b (J x) v) l
      (𝓝 (metricJetRmComponent b P v)) :=
    tendsto_finsetSum _ fun i _ => (hq (v 3) i).mul (hR (v 2) (v 0) (v 1) i)
  exact Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_finsetSum _ fun v _ =>
    tendsto_finsetSum _ fun w _ => (((tendsto_finsetProd _ fun a _ => hi (v a) (w a)).mul
      (hT v)).mul (hT w)))

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]

/-- The invariant norm at a chart center is exactly the algebraic function of its two-jet. -/
theorem riemannCurvatureNorm_eq_metricJetCurvatureNorm (g : SmoothRiemannianMetric I M) (x : M) :
    riemannCurvatureNorm g x = metricJetCurvatureNorm (chartModelBasis E)
      (jet2 (chartGramPi g x) (extChartAt I x x)) := by
  let y := extChartAt I x x
  let J := jet2 (chartGramPi g x) y
  let b := centeredChartTangentBasis (I := I) x
  have hy : y ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless
      (I := I) x ((extChartAt I x).map_source (mem_extChartAt_source x))
  have hs (z : E) (hz : z ∈ interior (extChartAt I x).target) :
      ContDiffAt ℝ ∞ (chartGramPi g x) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (chartGramOnE_contDiffOn g x i j).contDiffAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  have hG := (hs y hy).differentiableAt (by simp)
  have hG1 := Filter.eventually_of_mem (isOpen_interior.mem_nhds hy)
    (fun z hz => (hs z hz).differentiableAt (by simp))
  have hG2 := ((hs y hy).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hQ i j : J.1 i j = chartGramMatrix g x x i j := by
    simp only [J, jet2, chartGramPi, chartGramOnE_def, y,
      mem_extChartAt_source, PartialEquiv.left_inv]
  have hV (v : Fin 4 → Fin (Module.finrank ℝ E)) :
      tensor0SComponent (metricRm04At g x) (fun i => b i) v =
        metricJetRmComponent (chartModelBasis E) J v := by
    have hvec : (fun a => b (v a)) = vec4 (I := I) (b (v 0)) (b (v 1)) (b (v 2)) (b (v 3)) := by
      funext a; fin_cases a <;> rfl
    rw [tensor0SComponent_apply, hvec]
    change metricRm04StandardAt g x _ _ _ _ = _
    rw [metricRm04StandardAt_centeredChartBasis_eq_jet g x hG hG1 hG2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hQ (v 3) i).symm
  unfold riemannCurvatureNorm metricJetCurvatureNorm
  apply congrArg Real.sqrt
  rw [normSq0S_eq_coord g x 4 b _ (chartInvGramOnE_metricInverseInBasis g x)]
  unfold coordInner0S
  simp only [← jet2_chartGram_invGram g x y, ← hV, J, y, b]

end DifferentialGeometry
