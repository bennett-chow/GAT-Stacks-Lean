/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateMixedJets
import RicciFlow.Analysis.Calculus.Compactness.FiniteLinearCombination
import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Operator

/-! # Actual backward-time Euclidean coefficients for adjoint compactness -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual backward-time Euclidean principal matrix entries, drift vector
and negative scalar potential are smooth on each reflected working time set. -/
theorem contDiffOn_backward_euclidean_coefficients
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (B : ℝ) (p : M) {J : Set ℝ} (hJ : ∀ t ∈ J, B - t ∈ Icc c b) :
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPrincipalCoefficient
        (fun t => S.base.metric (B - t)) p i j (parabolicPoint z.1 z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => ∑ k, parabolicChartDriftCoefficient
        (fun t => S.base.metric (B - t)) p k (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPotentialCoefficient (I := I)
        (fun t x => -metricScalarAt (S.base.metric (B - t)) x) p (parabolicPoint z.1 z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  have hs := contDiffOn_chart_coefficients_closed_window S hS hac hcb hcarrier hreg p
  have he : ContDiff ℝ ∞ (fun z : ℝ × Ec (E := E) =>
      (B - z.1, (toEuclidean (E := E)).symm z.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk
      ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)
  have hm : MapsTo (fun z : ℝ × Ec (E := E) =>
      (B - z.1, (toEuclidean (E := E)).symm z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (Icc c b ×ˢ (extChartAt I p).target) := fun z hz => ⟨hJ z.1 hz.1, hz.2⟩
  simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
    parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient, euclideanChartPoint,
    parabolicPoint_time, parabolicPoint_space]
  simp only [chartInvGramOnE_def] at hs
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using (hs.1 i j).comp he.contDiffOn hm
  · simpa only [Function.comp_def, Pi.smul_apply'] using
      (ContDiffOn.sum fun k _ => ((hs.2.1 k).comp he.contDiffOn hm).smul
        (contDiffOn_const (c := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)))
  · simpa only [Function.comp_def] using (hs.2.2.comp he.contDiffOn hm).neg

/-- Intrinsic Ricci flow convergence supplies canonical smooth convergence of
all actual Euclidean coefficients after explicit backward-time reflection. -/
theorem mapCInfConvergence_backward_euclidean_coefficients
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (B : ℝ) (p : M) :
    (∀ i j, MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (fun n z => parabolicChartPrincipalCoefficient
        (fun t => (S n).base.metric (B - t)) p i j (parabolicPoint z.1 z.2))
      (fun z => parabolicChartPrincipalCoefficient
        (fun t => S₀.base.metric (B - t)) p i j (parabolicPoint z.1 z.2))) ∧
    MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (fun n z => ∑ k, parabolicChartDriftCoefficient
        (fun t => (S n).base.metric (B - t)) p k (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
      (fun z => ∑ k, parabolicChartDriftCoefficient
        (fun t => S₀.base.metric (B - t)) p k (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) ∧
    MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (fun n z => parabolicChartPotentialCoefficient (I := I)
        (fun t x => -metricScalarAt ((S n).base.metric (B - t)) x) p (parabolicPoint z.1 z.2))
      (fun z => parabolicChartPotentialCoefficient (I := I)
        (fun t x => -metricScalarAt (S₀.base.metric (B - t)) x) p (parabolicPoint z.1 z.2)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let F : ℝ × Ec (E := E) → ℝ × E := fun z => (B - z.1, (toEuclidean (E := E)).symm z.2)
  let U := Ioo (B - b) (B - c) ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
  have hU : IsOpen U := isOpen_Ioo.prod
    ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous)
  have hV := isOpen_Ioo (a := c) (b := b) |>.prod (isOpen_extChartAt_target (I := I) p)
  have hF : ContDiffOn ℝ ∞ F U :=
    ((contDiff_const.sub contDiff_fst).prodMk
      ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)).contDiffOn
  have hm : MapsTo F U (Ioo c b ×ˢ (extChartAt I p).target) := by
    intro z hz
    exact ⟨⟨by dsimp [F]; linarith [hz.1.2], by dsimp [F]; linarith [hz.1.1]⟩, hz.2⟩
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :=
    contDiffOn_chart_coefficients_closed_window T hT hac hcb hcarrier hreg p
  have hsub : Ioo c b ×ˢ (extChartAt I p).target ⊆ Icc c b ×ˢ (extChartAt I p).target :=
    prod_mono_left Ioo_subset_Icc_self
  have hd (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) (k : Fin (Module.finrank ℝ
    E)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Ec (E := E) => parabolicChartDriftCoefficient
        (fun t => T.base.metric (B - t)) p k (parabolicPoint z.1 z.2)) U := by
    simpa only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
      parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient,
      euclideanChartPoint, parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def,
      Function.comp_def] using (((hs T hT).2.1 k).mono hsub).comp hF hm
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · simpa only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
    parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient, euclideanChartPoint,
    parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def, Function.comp_def] using
    (mapCInfConvergenceOnCompacts_spacetime_chartInvGram
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j).precomp hU hV hF hm
        (fun n => ((hs (S n) (hS n)).1 i j).mono hsub) (((hs S₀ hS₀).1 i j).mono hsub)
  · apply RicciFlow.Analysis.Compactness.mapCInfConvergence_sum_smul hU
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    · intro k
      simpa only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
        parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient,
        euclideanChartPoint, parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def,
        Function.comp_def] using (mapCInfConvergenceOnCompacts_spacetime_chartDrift
        S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p k).precomp hU hV hF hm
          (fun n => ((hs (S n) (hS n)).2.1 k).mono hsub) (((hs S₀ hS₀).2.1 k).mono hsub)
    · intro k n
      exact hd (S n) (hS n) k
    · exact hd S₀ hS₀
  · have hp := (mapCInfConvergenceOnCompacts_spacetime_metricScalar
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p).precomp hU hV hF hm
        (fun n => (hs (S n) (hS n)).2.2.mono hsub) ((hs S₀ hS₀).2.2.mono hsub)
    simpa only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
      parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient,
      euclideanChartPoint, parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def,
      Function.comp_def, neg_apply, ContinuousLinearMap.id_apply, F, U] using
      mapCInfConvergence_clm hU (-(ContinuousLinearMap.id ℝ ℝ)) hp
      (fun n => ((hs (S n) (hS n)).2.2.mono hsub).comp hF hm)
      (((hs S₀ hS₀).2.2.mono hsub).comp hF hm)

/-- Every actual Euclidean adjoint coefficient jet converges uniformly on
compact backward-time working cylinders, including their time endpoints. -/
theorem tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (B : ℝ) (p : M)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J)
    (hJt : J ⊆ Ioo (B - b) (B - c))
    {K : Set (Ec (E := E))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (q r : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (fun t => (S n).base.metric (B - t)) p i j
          (parabolicPoint t y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (fun t => S₀.base.metric (B - t)) p i j
          (parabolicPoint t y)) J z.1) z.2) atTop (J ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => (∑ k, parabolicChartDriftCoefficient (fun t => (S n).base.metric (B - t)) p k
          (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) J z.1)
          z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => (∑ k, parabolicChartDriftCoefficient (fun t => S₀.base.metric (B - t)) p k
          (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)) J z.1)
          z.2) atTop (J ×ˢ K) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) (fun t x => -metricScalarAt ((S
          n).base.metric (B - t)) x) p (parabolicPoint t y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) (fun t x => -metricScalarAt
          (S₀.base.metric (B - t)) x) p (parabolicPoint t y)) J z.1) z.2) atTop (J ×ˢ K) := by
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :=
    contDiffOn_backward_euclidean_coefficients T hT hac hcb hcarrier hreg B p
      (J := Ioo (B - b) (B - c)) (fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hc := mapCInfConvergence_backward_euclidean_coefficients
    S hS S₀ hS₀ hac hcb hcarrier hreg R hconv B p
  have hV := (isOpen_extChartAt_target (I := I) p).preimage
    (toEuclidean (E := E)).symm.continuous
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo hV hJ hJc hJt hK hKt (hc.1 i j)
      (fun n => (hs (S n) (hS n)).1 i j) ((hs S₀ hS₀).1 i j) q r
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo hV hJ hJc hJt hK hKt hc.2.1
      (fun n => (hs (S n) (hS n)).2.1) (hs S₀ hS₀).2.1 q r
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo hV hJ hJc hJt hK hKt hc.2.2
      (fun n => (hs (S n) (hS n)).2.2) (hs S₀ hS₀).2.2 q r

end RicciFlow.Geometry.Flow.Compactness
