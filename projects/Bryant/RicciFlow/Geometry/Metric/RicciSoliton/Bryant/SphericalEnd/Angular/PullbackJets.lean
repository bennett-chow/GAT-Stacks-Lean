/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformJets
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartMetric
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality

/-! # Testing intrinsic smooth metric convergence under a fixed smooth map

Qin's covariant-to-coordinate estimates give convergence of every coefficient in
a target chart. We compose with the given map and evaluate on two pushed-forward
constant vectors. The derivative of the coordinate map and the components of both
vectors are independent of the metric sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem chartGram_convergence (G : ℕ → SmoothRiemannianMetric I M)
    (g R : SmoothRiemannianMetric I M) (hc : MetricCInfConvergenceOnCompacts G g R)
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => chartGramOnE (G n) p i j) (chartGramOnE g p i j) := by
  intro K hK hKU m ε hε
  have he (r : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K,
      mapDerivNorm r (chartGramOnE (G n) p i j) (chartGramOnE g p i j) y ≤ ε := by
    obtain ⟨N,hN⟩ := uniform_chartGram_jets_of_metricDerivNormSupOn
      R (fun n (_ : Unit) => G n) (fun _ => g) univ
      (fun L hL k δ hδ => by
        obtain ⟨N, hN⟩ := hc L hL k δ hδ
        exact ⟨N, fun n hn _ _ => hN n hn⟩) p hK hKU r i j ε hε
    filter_upwards [eventually_ge_atTop N] with n hn y hy
    have hcd (B : SmoothRiemannianMetric I M) :
        ContDiffAt ℝ (r : ℕ∞ω) (chartGramOnE B p i j) y :=
      ((chartGramOnE_contDiffOn B p i j).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hKU hy))).of_le (by simp)
    change ‖iteratedFDeriv ℝ r (chartGramOnE (G n) p i j - chartGramOnE g p i j) y‖ ≤ ε
    rw [iteratedFDeriv_sub_apply (hcd _) (hcd _)]
    exact hN n hn () (mem_univ _) y hy
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((finite_Iic m).eventually_all.mpr (fun r _ => he r))
  exact ⟨N, fun n hn r hr y hy => hN n hn r hr y hy⟩

private theorem mapCInf_sumOn {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype ι] {U : Set D} (hU : IsOpen U) {A : ι → ℕ → D → ℝ} {B : ι → D → ℝ}
    (h : ∀ i, MapCInfConvergenceOnCompacts U (A i) (B i))
    (ha : ∀ i n, ContDiffOn ℝ ∞ (A i n) U) (hb : ∀ i, ContDiffOn ℝ ∞ (B i) U) :
    MapCInfConvergenceOnCompacts U (fun n y => ∑ i, A i n y) (fun y => ∑ i, B i y) := by
  let F := fun z : ι → ℝ => ∑ i, z i
  have hF : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  exact (mapCInfConvergence_pi hU h ha hb).comp hU isOpen_univ (mapCInfConvergence_const F)
    (fun n => contDiffOn_pi.mpr (fun i => ha i n)) (contDiffOn_pi.mpr hb)
    (fun _ => hF.contDiffOn) hF.contDiffOn (mapsTo_univ ..) (fun _ => mapsTo_univ ..)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary jets of a metric pulled back by a fixed smooth map converge
on compact subsets of the Euclidean source, in any two fixed directions. -/
theorem MetricCInfConvergenceOnCompacts.pullback_eval
    {G : ℕ → SmoothRiemannianMetric I M} {g R : SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g R) {U : Set V} (hU : IsOpen U)
    {φ : V → M} (hφ : ContMDiffOn 𝓘(ℝ, V) I ∞ φ U) (v w : V) :
    MapCInfConvergenceOnCompacts U
      (fun n y => pullbackMetricCoefficients (G n) φ y v w)
      (fun y => pullbackMetricCoefficients g φ y v w) := by
  classical
  apply MapCInfConvergenceOnCompacts.of_nhds
  intro y₀ hy₀
  let p := φ y₀
  let e := extChartAt I p
  let W := U ∩ φ ⁻¹' e.source
  have hW : IsOpen W :=
    hφ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source p)
  have hy₀' : y₀ ∈ W := ⟨hy₀, mem_extChartAt_source p⟩
  refine ⟨W, hW.mem_nhds hy₀', ?_⟩
  let A := fun y => e (φ y)
  have hsrc (y : V) (hy : y ∈ W) : φ y ∈ (chartAt H p).source := by
    have hh : φ y ∈ (extChartAt I p).source := hy.2
    rwa [extChartAt_source] at hh
  have hA : ContDiffOn ℝ ∞ A W :=
    ((contMDiffOn_extChartAt (I := I) (x := p)).comp (hφ.mono inter_subset_left) hsrc).contDiffOn
  have hmap : MapsTo A W e.target := fun _ hy => e.map_source hy.2
  let idx := Fin (Module.finrank ℝ E)
  let a := fun (u : V) (i : idx) (y : V) =>
    ((chartModelBasis E).coord i) (fderiv ℝ A y u)
  have ha (u : V) (i : idx) : ContDiffOn ℝ ∞ (a u i) W := by
    intro y hy
    apply (((chartModelBasis E).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp _ _)
      |>.contDiffWithinAt
    exact ((hA.contDiffAt (hW.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const
  let term := fun (B : SmoothRiemannianMetric I M) (i j : idx) y =>
    (a v i y * a w j y) * chartGramOnE B p i j (A y)
  have ht (B : SmoothRiemannianMetric I M) (i j : idx) : ContDiffOn ℝ ∞ (term B i j) W :=
    ((ha v i).mul (ha w j)).mul ((chartGramOnE_contDiffOn B p i j).comp hA hmap)
  have hterm (i j : idx) : MapCInfConvergenceOnCompacts W
      (fun n => term (G n) i j) (term g i j) := by
    have hj := (mapCInfConvergence_const A).comp hW (isOpen_extChartAt_target p)
      (chartGram_convergence G g R hc p i j) (fun _ => hA) hA
      (fun n => chartGramOnE_contDiffOn (G n) p i j) (chartGramOnE_contDiffOn g p i j)
      hmap (fun _ => hmap)
    exact mapCInfConvergence_mul hW (mapCInfConvergence_const (fun y => a v i y * a w j y))
      hj (fun _ => (ha v i).mul (ha w j)) ((ha v i).mul (ha w j))
      (fun n => (chartGramOnE_contDiffOn (G n) p i j).comp hA hmap)
      ((chartGramOnE_contDiffOn g p i j).comp hA hmap)
  have hsum := mapCInf_sumOn hW (fun i => mapCInf_sumOn hW (hterm i) (fun j n => ht (G n) i j)
    (ht g i)) (fun i n => ContDiffOn.sum fun j _ => ht (G n) i j)
    (fun i => ContDiffOn.sum fun j _ => ht g i j)
  have heq (B : SmoothRiemannianMetric I M) (y : V) (hy : y ∈ W) :
      pullbackMetricCoefficients B φ y v w = ∑ i, ∑ j, term B i j y := by
    have hy' := hsrc y hy
    have hD : fderiv ℝ A y =
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (φ y)).comp
          (mfderiv 𝓘(ℝ, V) I φ y) := by
      have h₁ := mfderiv_comp y (mdifferentiableAt_extChartAt (I := I) hy')
        ((hφ.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp))
      have h₂ := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy'
      ext u
      have h₃ := congrArg (fun L => L u) h₁
      have h₄ := congrArg (fun L => L (mfderiv 𝓘(ℝ, V) I φ y u)) h₂
      rw [mfderiv_eq_fderiv] at h₃
      exact h₃.trans h₄.symm
    rw [pullbackMetricCoefficients_apply,
      g_inner_eq_chart_sum B p (show φ y ∈ (trivializationAt E (TangentSpace I) p).baseSet
        from hy') hy.2]
    simp only [term, a, hD, ContinuousLinearMap.comp_apply]
    rfl
  exact hsum.congr_eventually hW (.of_forall (fun n y hy => heq (G n) y hy))
    (fun y hy => heq g y hy)

end DifferentialGeometry.CheegerGromovCompactness
