/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.ClosedCoefficientJets
import RicciFlow.Analysis.Calculus.Compactness.MixedToFullJetConvergence
import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Operator

/-! # Forward Euclidean heat coefficients on the original closed time window

Actual intrinsic Ricci metric convergence produces all mixed jets of the
Euclidean principal matrix and vector drift used by the homogeneous forward
parabolic operator. The time variable is unchanged, and time derivatives are
within the original closed window, including its terminal face. The spatial
coordinate change is the actual continuous linear equivalence `toEuclidean`;
no isometry, future extension, or supplied coefficient convergence is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Calculus.Compactness

private theorem mixed_jets_precomp_equiv
    {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : G ≃L[ℝ] E) {J : Set ℝ} {K : Set G}
    {f : ℕ → ℝ → E → F} {g : ℝ → E → F} (q r : ℕ)
    (h : TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f n t y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => g t y) J z.1) z.2)
      atTop (J ×ˢ (e '' K))) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f n t (e y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => g t (e y)) J z.1) z.2)
      atTop (J ×ˢ K) := by
  let A := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft F
    (fun _ : Fin r => e)
  have hm : J ×ˢ K ⊆ (fun z : ℝ × G => (z.1, e z.2)) ⁻¹' (J ×ˢ (e '' K)) :=
    fun z hz => ⟨hz.1, ⟨z.2, hz.2, rfl⟩⟩
  have hc := A.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn
    ((h.comp (fun z : ℝ × G => (z.1, e z.2))).mono hm)
  have heq (v : E → F) (y : G) :
      A (iteratedFDeriv ℝ r v (e y)) = iteratedFDeriv ℝ r (v ∘ e) y := by
    simpa only [A, ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply,
      preimage_univ, iteratedFDerivWithin_univ] using
      (e.iteratedFDerivWithin_comp_right v uniqueDiffOn_univ (mem_univ _) r).symm
  exact (hc.congr (Eventually.of_forall fun n z _ => heq _ _)).congr_right
    (fun z _ => heq _ _)

private theorem mixed_jets_sum_smul
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {J : Set ℝ} {U K : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hJc : IsCompact J)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v : ι → F) {f : ι → ℕ → ℝ → E → ℝ} {g : ι → ℝ → E → ℝ}
    (hf : ∀ i n, ContDiffOn ℝ ∞ (Function.uncurry (f i n)) (J ×ˢ U))
    (hg : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (g i)) (J ×ˢ U))
    (h : ∀ i q r, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f i n t y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => g i t y) J z.1) z.2)
      atTop (J ×ˢ U)) (q r : ℕ) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => ∑ i, f i n t y • v i) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => ∑ i, g i t y • v i) J z.1) z.2)
      atTop (J ×ˢ K) := by
  let L : (ι → ℝ) →ₗ[ℝ] F :=
    { toFun := fun z => ∑ i, z i • v i
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
  have hQs : J ×ˢ K ⊆ J ×ˢ U := prod_mono_right hKU
  have hfull (i : ι) (k : ℕ) :=
    (tendstoUniformlyOn_full_jets_of_mixed_jets hJ hacc hU (f i) (g i)
      (Eventually.of_forall (hf i)) (hg i) (h i) k).mono hQs
  have hp := tendstoUniformlyOn_within_jets_pi (hJ.prod hU.uniqueDiffOn)
    (hJc.prod hK) hQs (fun n i => hf i n) hg hfull
  have hc := tendstoUniformlyOn_within_jets_clm (hJ.prod hU.uniqueDiffOn) hQs
    (fun n => contDiffOn_pi.mpr (fun i => hf i n)) (contDiffOn_pi.mpr hg)
    hp L.toContinuousLinearMap
  exact tendstoUniformlyOn_mixed_jets_of_full_within_jets hJ hU hQs
    (fun n => L.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun i => hf i n)))
    (L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hg)) hc q r

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual Ricci solutions produce smooth principal entries and vector drift
on their original closed working cylinder in Euclidean coordinates. -/
theorem contDiffOn_forward_euclidean_heat_coefficients_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPrincipalCoefficient S.base.metric
        p i j (parabolicPoint z.1 z.2))
      (Icc c b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => ∑ k, parabolicChartDriftCoefficient S.base.metric
        p k (parabolicPoint z.1 z.2) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
      (Icc c b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  have hs := contDiffOn_chart_coefficients_closed_window S hS hac hcb hcarrier hreg p
  have he : ContDiff ℝ ∞ (fun z : ℝ × Ec (E := E) =>
      (z.1, (toEuclidean (E := E)).symm z.2)) :=
    contDiff_fst.prodMk ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)
  have hm : MapsTo (fun z : ℝ × Ec (E := E) =>
      (z.1, (toEuclidean (E := E)).symm z.2))
      (Icc c b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (Icc c b ×ˢ (extChartAt I p).target) := fun _ hz => hz
  simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
    parabolicChartChristoffelCoefficient, euclideanChartPoint,
    parabolicPoint_time, parabolicPoint_space]
  simp only [chartInvGramOnE_def] at hs
  refine ⟨fun i j => ?_, ?_⟩
  · simpa only [Function.comp_def] using (hs.1 i j).comp he.contDiffOn hm
  · simpa only [Function.comp_def, Pi.smul_apply'] using
      (ContDiffOn.sum fun k _ => ((hs.2.1 k).comp he.contDiffOn hm).smul
        (contDiffOn_const (c := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)))

/-- Intrinsic convergence gives all actual forward Euclidean heat coefficient
jets, with the original closed time differentiation set and the actual vector drift. -/
theorem tendstoUniformlyOn_mixed_forward_euclidean_heat_coefficient_jets_closed_window
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) {K : Set (Ec (E := E))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (q r : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (S n).base.metric p i j
          (parabolicPoint t y)) (Icc c b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient S₀.base.metric p i j
          (parabolicPoint t y)) (Icc c b) z.1) z.2) atTop (Icc c b ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => ∑ k, parabolicChartDriftCoefficient (S n).base.metric p k
          (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (Icc c b) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => ∑ k, parabolicChartDriftCoefficient S₀.base.metric p k
          (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (Icc c b) z.1) z.2) atTop (Icc c b ×ˢ K) := by
  let e := (toEuclidean (E := E)).symm
  let V := e ⁻¹' (extChartAt I p).target
  have hV : IsOpen V := (isOpen_extChartAt_target p).preimage e.continuous
  have ht {L : Set (Ec (E := E))} (hL : IsCompact L) (hLt : L ⊆ V) (q r : ℕ) :=
    tendstoUniformlyOn_mixed_chart_heat_coefficient_jets_closed_window
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p (hL.image e.continuous)
      (image_subset_iff.mpr hLt) q r
  have ha {L : Set (Ec (E := E))} (hL : IsCompact L) (hLt : L ⊆ V)
      (i j : Fin (Module.finrank ℝ E)) (q r : ℕ) :
      TendstoUniformlyOn
        (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
          (fun t => parabolicChartPrincipalCoefficient (S n).base.metric p i j
            (parabolicPoint t y)) (Icc c b) z.1) z.2)
        (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
          (fun t => parabolicChartPrincipalCoefficient S₀.base.metric p i j
            (parabolicPoint t y)) (Icc c b) z.1) z.2) atTop (Icc c b ×ˢ L) := by
    simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def, e] using
      mixed_jets_precomp_equiv e q r ((ht hL hLt q r).1 i j)
  have hb {L : Set (Ec (E := E))} (hL : IsCompact L) (hLt : L ⊆ V)
      (k : Fin (Module.finrank ℝ E)) (q r : ℕ) :
      TendstoUniformlyOn
        (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
          (fun t => parabolicChartDriftCoefficient (S n).base.metric p k
            (parabolicPoint t y)) (Icc c b) z.1) z.2)
        (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
          (fun t => parabolicChartDriftCoefficient S₀.base.metric p k
            (parabolicPoint t y)) (Icc c b) z.1) z.2) atTop (Icc c b ×ˢ L) := by
    simpa only [parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient,
      parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, chartInvGramOnE_def, e] using
      mixed_jets_precomp_equiv e q r ((ht hL hLt q r).2 k)
  refine ⟨fun i j => ha hK hKt i j q r, ?_⟩
  let : ProperSpace (Ec (E := E)) := FiniteDimensional.proper ℝ (Ec (E := E))
  obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK hV hKt
  have hUt : interior L ⊆ V := interior_subset.trans hLt
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T)
      (k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Ec (E := E) =>
        parabolicChartDriftCoefficient T.base.metric p k (parabolicPoint z.1 z.2))
        (Icc c b ×ˢ interior L) := by
    have he : ContDiff ℝ ∞ (fun z : ℝ × Ec (E := E) => (z.1, e z.2)) :=
      contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
    have hm : MapsTo (fun z : ℝ × Ec (E := E) => (z.1, e z.2))
        (Icc c b ×ˢ interior L) (Icc c b ×ˢ (extChartAt I p).target) :=
      fun _ hz => ⟨hz.1, hUt hz.2⟩
    simpa only [parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient,
      parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space, chartInvGramOnE_def, Function.comp_def, e] using
      ((contDiffOn_chart_coefficients_closed_window T hT hac hcb hcarrier hreg p).2.1 k).comp
        he.contDiffOn hm
  exact mixed_jets_sum_smul (uniqueDiffOn_Icc hcb)
    (by rw [closure_interior_Icc hcb.ne]) isCompact_Icc
    isOpen_interior hK hKL (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    (f := fun k n t y => parabolicChartDriftCoefficient (S n).base.metric p k
      (parabolicPoint t y))
    (g := fun k t y => parabolicChartDriftCoefficient S₀.base.metric p k
      (parabolicPoint t y))
    (fun k n => hs (S n) (hS n) k) (hs S₀ hS₀)
    (fun k q r => (hb hL hLt k q r).mono (prod_mono_right interior_subset)) q r

end RicciFlow.Geometry.Flow.Compactness
