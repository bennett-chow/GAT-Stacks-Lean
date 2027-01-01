/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.RiemannNormJet
import RicciFlow.Analysis.Calculus.SecondJetComposition
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform control of the actual curvature tensor difference

The subtraction is in one tangent tensor fiber and the norm uses the fixed
reference metric. This is stronger than comparing scalar values of curvature norms.
-/

noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def differenceNormSq {d : ℕ} (b : Fin d → E) (q : MatJet E d × MatJet E d) : ℝ :=
  ∑ s : Fin 4 → Fin d, ∑ t : Fin 4 → Fin d,
    (∏ j : Fin 4, (Matrix.of q.1.1)⁻¹ (s j) (t j)) *
      (jetRm04 b q.2 (s 0) (s 1) (s 2) (s 3) -
        jetRm04 b q.1 (s 0) (s 1) (s 2) (s 3)) *
      (jetRm04 b q.2 (t 0) (t 1) (t 2) (t 3) -
        jetRm04 b q.1 (t 0) (t 1) (t 2) (t 3))

private theorem differenceNormSq_self {d : ℕ} (b : Fin d → E) (p : MatJet E d) :
    differenceNormSq b (p, p) = 0 := by simp [differenceNormSq]

private theorem continuousAt_sqrt_differenceNormSq {d : ℕ} (b : Fin d → E)
    {p : MatJet E d} (hp : (Matrix.of p.1).det ≠ 0) :
    ContinuousAt (fun q => Real.sqrt (differenceNormSq b q)) (p, p) := by
  have hR (i j k l : Fin d) :
      ContDiffAt ℝ ∞ (fun q => jetRm04 b q i j k l) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
      (contDiffAt_pi.mp (contDiffAt_jetRm04 b hp) i) j) k) l
  apply Real.continuous_sqrt.continuousAt.comp
  apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
  apply ContDiffAt.sum
  intro s _
  apply ContDiffAt.sum
  intro t _
  exact (((contDiffAt_prod fun j _ =>
    (contDiffAt_jetInvGram hp (s j) (t j)).comp (p, p) contDiffAt_fst).mul
    (((hR (s 0) (s 1) (s 2) (s 3)).comp (p, p) contDiffAt_snd).sub
      ((hR (s 0) (s 1) (s 2) (s 3)).comp (p, p) contDiffAt_fst))).mul
    (((hR (t 0) (t 1) (t 2) (t 3)).comp (p, p) contDiffAt_snd).sub
      ((hR (t 0) (t 1) (t 2) (t 3)).comp (p, p) contDiffAt_fst)))

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private theorem actual_differenceNormSq (g₀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) {y : E} (hy : y ∈ (chartAt E α).target) :
    normSq0S g₀ ((extChartAt 𝓘(ℝ, E) α).symm y) 4
      (metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y) -
        metricRm04At g₀ ((extChartAt 𝓘(ℝ, E) α).symm y)) =
      differenceNormSq (chartModelBasis E) (jet2 (chartGramPi g₀ α) y,
        jet2 (chartGramPi g α) y) := by
  have hx : (extChartAt 𝓘(ℝ, E) α).symm y ∈ (chartAt E α).source := by
    simpa using (chartAt E α).map_target hy
  rw [normSq0S_eq_chart_components g₀ α _ hx]
  have hcomp (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (s : Fin 4 → Fin (Module.finrank ℝ E)) :
      metricRm04At h ((extChartAt 𝓘(ℝ, E) α).symm y)
        (fun j => chartBasisVecFiber (I := 𝓘(ℝ, E)) α (s j)
          ((extChartAt 𝓘(ℝ, E) α).symm y)) =
      jetRm04 (chartModelBasis E) (jet2 (chartGramPi h α) y) (s 0) (s 1) (s 2) (s 3) := by
    rw [← metricRm04StandardAt_chart_eq_jetRm04 h α (by simpa using hy)]
    unfold metricRm04StandardAt tensor04StandardAt
    congr 1
    funext j
    fin_cases j <;> simp [vec4]
  simp only [sub_apply, hcomp, differenceNormSq]
  rfl

/-- On a compact reference chart, original metric derivatives through order two
control the reference Riemannian norm of the actual curvature tensor difference.
The reference metric, chart, compact set, and epsilon determine delta before every
candidate metric and point. -/
theorem metricRm04At_chart_uniform_reference_norm_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ α) y‖ < δ) →
      Real.sqrt (normSq0S g₀ ((extChartAt 𝓘(ℝ, E) α).symm y) 4
        (metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y) -
          metricRm04At g₀ ((extChartAt 𝓘(ℝ, E) α).symm y))) < ε := by
  have hU := (chartAt E α).open_target
  have hG := chartGramPi_contDiffOn g₀ α
  have hd := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdd := hd.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hjet : ContinuousOn (jet2 (chartGramPi g₀ α)) (chartAt E α).target :=
    hG.continuousOn.prodMk (hd.continuousOn.prodMk hdd.continuousOn)
  let J := fun y => (jet2 (chartGramPi g₀ α) y, jet2 (chartGramPi g₀ α) y)
  have hC : IsCompact (J '' K) :=
    hK.image_of_continuousOn ((hjet.prodMk hjet).mono hKU)
  let Φ := fun q => Real.sqrt (differenceNormSq (chartModelBasis E) q)
  have hΦ : ∀ a ∈ J '' K, ContinuousAt Φ a := by
    rintro a ⟨y, hy, rfl⟩
    apply continuousAt_sqrt_differenceNormSq (chartModelBasis E)
    exact ne_of_gt (chartGramMatrix_det_pos g₀ α ((chartAt E α).map_target (hKU hy)))
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_uniformity_dist.mp
    (hC.uniformContinuousAt_of_continuousAt Φ hΦ (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun g y hy hclose => ?_⟩
  have hdist : dist (J y) (jet2 (chartGramPi g₀ α) y, jet2 (chartGramPi g α) y) < δ := by
    change dist (jet2 (chartGramPi g₀ α) y, jet2 (chartGramPi g₀ α) y)
      (jet2 (chartGramPi g₀ α) y, jet2 (chartGramPi g α) y) < δ
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      dist_eq_norm, norm_sub_rev, norm_jet2_sub_eq_max_iterated]
    exact max_lt (hclose 0 (by omega)) (max_lt (hclose 1 (by omega)) (hclose 2 (by omega)))
  have hout := ht hdist (mem_image_of_mem J hy)
  rw [actual_differenceNormSq g₀ g α (hKU hy)]
  simpa only [Set.mem_ofPred_eq, Φ, J, differenceNormSq_self, Real.sqrt_zero,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using hout

/-- The same metric-two-jet control works simultaneously for every pair of
reference-unit tangent vectors, not only coordinate basis planes. -/
theorem metricRm04StandardAt_chart_uniform_unit_plane_tolerance
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (y : E), y ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (chartGramPi g α) y -
        iteratedFDeriv ℝ j (chartGramPi g₀ α) y‖ < δ) →
      ∀ u v : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) α).symm y),
        g₀.inner _ u u = 1 → g₀.inner _ v v = 1 →
        |metricRm04StandardAt g _ u v v u - metricRm04StandardAt g₀ _ u v v u| < ε := by
  obtain ⟨δ, hδ, ht⟩ := metricRm04At_chart_uniform_reference_norm_tolerance g₀ α hK hKU ε hε
  refine ⟨δ, hδ, fun g y hy hclose u v hu hv => ?_⟩
  have hb := abs_apply_le_norm0S g₀ ((extChartAt 𝓘(ℝ, E) α).symm y) 4
    (metricRm04At g _ - metricRm04At g₀ _) (vec4 u v v u)
  have hp : (∏ a : Fin 4, Real.sqrt (g₀.inner _ ((vec4 u v v u) a)
      ((vec4 u v v u) a))) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    have hslot : g₀.inner _ ((vec4 u v v u) a) ((vec4 u v v u) a) = 1 := by
      fin_cases a <;> first | exact hu | exact hv
    rw [hslot, Real.sqrt_one]
  rw [hp, mul_one] at hb
  exact hb.trans_lt (ht g y hy hclose)

end DifferentialGeometry.Geometry.Curvature
