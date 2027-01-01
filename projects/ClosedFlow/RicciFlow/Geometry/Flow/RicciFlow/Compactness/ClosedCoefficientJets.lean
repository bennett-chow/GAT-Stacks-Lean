/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.MetricGramConvergence
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateMixedJets
import RicciFlow.Analysis.Calculus.Compactness.ClosedMixedJetConvergence

/-! # Actual heat coefficient jets through a closed Ricci flow time face

Intrinsic convergence of actual Ricci metrics produces all mixed jets of the
inverse Gram matrix and contracted Christoffel drift on the original closed
working cylinder. Time jets are within derivatives on that cylinder. No future
extension, supplied coefficient convergence, or assumed determinant bound is used.
These are the coefficients of the homogeneous forward heat operator; no scalar
potential is introduced.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Calculus.Compactness
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem actual_gram_det_pos (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    0 < (Matrix.of (jet2 (chartGramPi g p) y).1).det := by
  have hb : (extChartAt I p).symm y ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have hs := (extChartAt I p).map_target hy
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hs
  have heq : Matrix.of (jet2 (chartGramPi g p) y).1 =
      chartGramMatrix g p ((extChartAt I p).symm y) := by
    ext i j
    simp only [jet2, chartGramPi, chartGramOnE_def, Matrix.of_apply]
  rw [heq]
  exact chartGramMatrix_det_pos g p hb

/-- Actual Riemannian positivity produces a strictly positive determinant margin
on every compact chart cylinder, including both time endpoints. -/
theorem exists_pos_le_chartGram_det_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc c b ×ˢ K,
      δ ≤ (Matrix.of (chartGramPi (S.base.metric z.1) p z.2)).det := by
  classical
  let Q := Icc c b ×ˢ K
  let d (z : ℝ × E) := (Matrix.of (chartGramPi (S.base.metric z.1) p z.2)).det
  have hQc : IsCompact Q := isCompact_Icc.prod hK
  have hd : ContinuousOn d Q := by
    have hm := solution_metricCLMSection_contMDiffOn_closed
      S hS hac hcb (by rw [hcarrier]) hreg
    have he (i j : Fin (Module.finrank ℝ E)) :=
      (chartGramOnE_joint_contDiffOn S.base.metric (Icc c b) hm p i j).continuousOn
        |>.mono (prod_mono_right hKt)
    exact (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => he i j))
  by_cases hQ : Q.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hQc.exists_isMinOn hQ hd
    refine ⟨d z, actual_gram_det_pos (S.base.metric z.1) p (hKt hz.2), ?_⟩
    intro y hy
    exact hmin hy
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    exact (hQ ⟨z, hz⟩).elim

private theorem full_chartJetOperator_closed
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) {U K L : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hL : IsCompact L) (hUL : U ⊆ L)
    (hLt : L ⊆ (extChartAt I p).target)
    (A : MatJet E (Module.finrank ℝ E) → ℝ)
    (hA : ∀ J, (Matrix.of J.1).det ≠ 0 → ContDiffAt ℝ ∞ A J) (m : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ m
        (fun z : ℝ × E => A (jet2 (chartGramPi ((S n).base.metric z.1) p) z.2))
        (Icc c b ×ˢ U))
      (iteratedFDerivWithin ℝ m
        (fun z : ℝ × E => A (jet2 (chartGramPi (S₀.base.metric z.1) p) z.2))
        (Icc c b ×ˢ U)) atTop (Icc c b ×ˢ K) := by
  have hUt := hUL.trans hLt
  have hs := (uniqueDiffOn_Icc hcb).prod hU.uniqueDiffOn
  have hQ : IsCompact (Icc c b ×ˢ K) := isCompact_Icc.prod hK
  have hQs : Icc c b ×ˢ K ⊆ Icc c b ×ˢ U := prod_mono_right hKU
  have hm (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T)
      (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (T.base.metric z.1) p i j z.2)
        (Icc c b ×ˢ U) :=
    (chartGramOnE_joint_contDiffOn T.base.metric (Icc c b)
      (solution_metricCLMSection_contMDiffOn_closed T hT hac hcb (by rw [hcarrier]) hreg)
      p i j).mono (prod_mono_right hUt)
  have hms (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramPi (T.base.metric z.1) p z.2)
        (Icc c b ×ˢ U) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hm T hT i)
  have hc (i j : Fin (Module.finrank ℝ E)) (k : ℕ) :=
    (tendstoUniformlyOn_full_chartGram_jets_closed_window
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j hU hL hUL hLt k).mono hQs
  have hp := tendstoUniformlyOn_within_jets_pi hs hQ hQs
    (fun n i => contDiffOn_pi.mpr (hm (S n) (hS n) i))
    (fun i => contDiffOn_pi.mpr (hm S₀ hS₀ i))
    (fun i => tendstoUniformlyOn_within_jets_pi hs hQ hQs
      (fun n j => hm (S n) (hS n) i j) (hm S₀ hS₀ i) (hc i))
  have hj := tendstoUniformlyOn_within_jets_spatial_jet2
    (uniqueDiffOn_Icc hcb) hU hQs (fun n => hms (S n) (hS n)) (hms S₀ hS₀) hp
  let V := {J : MatJet E (Module.finrank ℝ E) | (Matrix.of J.1).det ≠ 0}
  have hdet : Continuous (fun J : MatJet E (Module.finrank ℝ E) => (Matrix.of J.1).det) :=
    (contDiff_det_of_entries (fun J : MatJet E (Module.finrank ℝ E) => Matrix.of J.1)
      (fun i j => contDiff_jetVal i j)).continuous
  have hV : IsOpen V := isOpen_ne.preimage hdet
  exact tendstoUniformlyOn_within_jets_comp hs hQ hQs
    (fun n => contDiffOn_spatial_jet2_cylinder (uniqueDiffOn_Icc hcb) hU (hms (S n) (hS n)))
    (contDiffOn_spatial_jet2_cylinder (uniqueDiffOn_Icc hcb) hU (hms S₀ hS₀)) hj hV
    (fun J hJ => (hA J hJ).contDiffWithinAt)
    (fun n z hz => (actual_gram_det_pos ((S n).base.metric z.1) p (hUt hz.2)).ne')
    (fun z hz => (actual_gram_det_pos (S₀.base.metric z.1) p (hUt hz.2)).ne') m

/-- Intrinsic convergence of actual Ricci flows controls every mixed jet of the
actual homogeneous heat coefficients on a closed working cylinder. The time
reference set is exactly `Icc c b`, even at its final face. -/
theorem tendstoUniformlyOn_mixed_chart_heat_coefficient_jets_closed_window
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (q r : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q
          (fun t => chartInvGramOnE ((S n).base.metric t) p i j y) (Icc c b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q
          (fun t => chartInvGramOnE (S₀.base.metric t) p i j y) (Icc c b) z.1) z.2)
      atTop (Icc c b ×ˢ K)) ∧
    (∀ k, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => -∑ i, ∑ j, chartInvGramOnE ((S n).base.metric t) p i j y *
          chartChristoffel ((S n).base.metric t) p i j k y) (Icc c b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => -∑ i, ∑ j, chartInvGramOnE (S₀.base.metric t) p i j y *
          chartChristoffel (S₀.base.metric t) p i j k y) (Icc c b) z.1) z.2)
      atTop (Icc c b ×ˢ K)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK (isOpen_extChartAt_target p) hKt
  let U := interior L
  have hUt : U ⊆ (extChartAt I p).target := interior_subset.trans hLt
  have hQ : Icc c b ×ˢ K ⊆ Icc c b ×ˢ U := prod_mono_right hKL
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :=
    contDiffOn_chart_coefficients_closed_window T hT hac hcb hcarrier hreg p
  have ho := full_chartJetOperator_closed S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p
    isOpen_interior hK hKL hL interior_subset hLt
  constructor
  · intro i j
    have hc := ho (fun J => (Matrix.of J.1)⁻¹ i j)
      (fun _ hJ => contDiffAt_jetInvGram hJ i j)
    have hi := tendstoUniformlyOn_within_jets_congr hQ
      (fun n z _ => jet2_chartGram_invGram ((S n).base.metric z.1) p z.2 i j)
      (fun z _ => jet2_chartGram_invGram (S₀.base.metric z.1) p z.2 i j) hc
    exact tendstoUniformlyOn_mixed_jets_of_full_within_jets
      (uniqueDiffOn_Icc hcb) isOpen_interior hQ
      (fun n => ((hs (S n) (hS n)).1 i j).mono (prod_mono_right hUt))
      (((hs S₀ hS₀).1 i j).mono (prod_mono_right hUt)) hi q r
  · intro k
    let A : MatJet E (Module.finrank ℝ E) → ℝ := fun J =>
      -∑ i, ∑ j, (Matrix.of J.1)⁻¹ i j * jetChristoffel (chartModelBasis E) J i j k
    have hA (J : MatJet E (Module.finrank ℝ E)) (hJ : (Matrix.of J.1).det ≠ 0) :
        ContDiffAt ℝ ∞ A J :=
      (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
        (contDiffAt_jetInvGram hJ i j).mul
          (contDiffAt_jetChristoffel (chartModelBasis E) hJ i j k)))).neg
    have heq (g : SmoothRiemannianMetric I M) (z : ℝ × E) (hz : z ∈ Icc c b ×ˢ U) :
        A (jet2 (chartGramPi g p) z.2) =
          -∑ i, ∑ j, chartInvGramOnE g p i j z.2 * chartChristoffel g p i j k z.2 := by
      have hgs : ContDiffOn ℝ ∞ (chartGramPi g p) (extChartAt I p).target :=
        contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn g p i j
      have hd := (hgs.contDiffAt ((isOpen_extChartAt_target p).mem_nhds
        (hUt hz.2))).differentiableAt (by simp)
      dsimp only [A]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [chartChristoffel_eq_jet g p hd i j k, jet2_chartGram_invGram]
    have hc := tendstoUniformlyOn_within_jets_congr hQ
      (fun n z hz => heq ((S n).base.metric z.1) z hz)
      (fun z hz => heq (S₀.base.metric z.1) z hz) (ho A hA)
    exact tendstoUniformlyOn_mixed_jets_of_full_within_jets
      (uniqueDiffOn_Icc hcb) isOpen_interior hQ
      (fun n => ((hs (S n) (hS n)).2.1 k).mono (prod_mono_right hUt))
      (((hs S₀ hS₀).2.1 k).mono (prod_mono_right hUt)) hc q r

end RicciFlow.Geometry.Flow.Compactness
