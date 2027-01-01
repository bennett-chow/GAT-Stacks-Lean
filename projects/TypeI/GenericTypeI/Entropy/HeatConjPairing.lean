module

public import GenericTypeI.Defs.PendingBamEntropy
public import GenericTypeI.Entropy.BamCor38
public import GenericTypeI.Entropy.PerelmanHarnack
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent

/-!
# The forward-heat / conjugate-heat pairing identity

Formalizes the pairing computation used in the proof of R. H. Bamler, *Entropy and heat kernel
bounds on a Ricci flow background*, arXiv:2008.07093v3 (`HK08-arxiv-3.tex`), Corollary 3.7:
if `u` solves the forward heat equation `□ u = 0` and `v` is a conjugate heat density
(`□* v = 0`) on a closed Ricci flow, then `t ↦ ∫ u(t) v(t) dg_t` is constant.

The proof pulls the flow back to the boundaryless lift, differentiates the integral with
`volume_variation_formula`, uses the two heat equations, and applies Green's identity
`integral_smul_laplacian_sub_eq_zero_family`.  This is the single-density version of the
pairing needed for Corollary 3.7; the product version is obtained by applying it to the
product flow.

This file is a candidate deliverable of packet `x-p4-bam-cor37-variance`; it is not part of
the published snapshot.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open MeasureTheory Set Filter
open scoped ENNReal Topology Manifold ContDiff

open _root_.Bundle Filter MeasureTheory Set
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

local instance instMS : MeasurableSpace M := borel M
local instance instBS : BorelSpace M := ⟨rfl⟩

theorem integral_mul_eq_of_heat_conjHeat_cor37
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : a ≤ b) (hcar : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular)
    {u : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) (flowG (I := I) S) u)
    {J : Set ℝ} {v : ℝ → M → ℝ} (hv : IsConjHeatDensityOn (I := I) S J v)
    (hJ : Set.Icc a b ⊆ J) :
    ∫ x, u b x * v b x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b) =
      ∫ x, u a x * v a x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let SL := S.pullback Φ
  have hSL : IsSolutionOn (I := 𝓘(Real, E)) SL := hS.pullback S Φ
  let uL : Real → BoundarylessLift I M → Real := fun t z => u t (Φ z)
  let vL : Real → BoundarylessLift I M → Real := fun t z => v t (Φ z)
  let F : Real → Real := fun t =>
    ∫ z, uL t z * vL t z
      ∂riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M) (SL.base.metric t)
  have hF_eq (t : Real) (ht : t ∈ Set.Icc a b) :
      F t = ∫ x, u t x * v t x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by
    have hmeas : riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
          (SL.base.metric t) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
      riemannianVolumeMeasure_pullback_cross (S.base.metric t) Φ
    have hcont : Continuous (fun z : BoundarylessLift I M => uL t z * vL t z) :=
      (((hu.sliceSmooth t ht).continuous).comp Φ.continuous).mul
        (((hv.contMDiff t (hJ ht)).continuous).comp Φ.continuous)
    dsimp only [F]
    rw [hmeas, integral_map Φ.symm.continuous.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [uL, vL, Φ.apply_symm_apply]
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hg : ∀ (x₀ : BoundarylessLift I M) (i j : Fin (Module.finrank Real E)),
        ContinuousOn
          (fun p : Real × BoundarylessLift I M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(Real, E))
              (SL.family.metric p.1) x₀ p.2 i j)
          (Set.Icc a b ×ˢ (trivializationAt E (TangentSpace 𝓘(Real, E)) x₀).baseSet) :=
      fun x₀ i j => (hSL.smoothMetric.metricTensor_cont.mono hcar).continuousOn_chartGram x₀ i j
    have huL_cont : ContinuousOn (fun p : Real × BoundarylessLift I M => uL p.1 p.2)
        (Set.Icc a b ×ˢ Set.univ) :=
      hu.jointCont.comp (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvL_cont : ContinuousOn (fun p : Real × BoundarylessLift I M => vL p.1 p.2)
        (Set.Icc a b ×ˢ Set.univ) :=
      (hv.jointSmooth.continuousOn.mono (Set.prod_mono hJ Set.Subset.rfl)).comp
        (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hc := integral_family_cont (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
      (g := SL.family.metric) (f := fun t z => uL t z * vL t z) isCompact_Icc hg
      (huL_cont.mul hvL_cont)
    refine hc.congr fun t _ => ?_
    simp [F, riemannianMeasureFamily_def, SolutionOn.family_metric]
  have hF_deriv (t : Real) (ht : t ∈ Set.Ioo a b) : HasDerivAt F 0 t := by
    have hIoo_J : Set.Ioo a b ⊆ J := fun s hs => hJ ⟨hs.1.le, hs.2.le⟩
    have hgram : ∀ (x₀ : BoundarylessLift I M) (i j : Fin (Module.finrank Real E)),
        ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
          (fun p : Real × BoundarylessLift I M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(Real, E))
              (SL.family.metric p.1) x₀ p.2 i j)
          (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace 𝓘(Real, E)) x₀).baseSet) :=
      fun x₀ i j => hSL.smoothMetric.chartGramMatrix_contDiffOn hreg x₀ i j
    have huL_sm : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
        (fun p : Real × BoundarylessLift I M => uL p.1 p.2) (Set.Ioo a b ×ˢ Set.univ) :=
      hu.jointSmooth.comp
        (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvL_sm : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
        (fun p : Real × BoundarylessLift I M => vL p.1 p.2) (Set.Ioo a b ×ˢ Set.univ) :=
      (hv.jointSmooth.mono (Set.prod_mono hIoo_J Set.Subset.rfl)).comp
        (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvar := first_var_joint (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
      (g_fam := SL.family.metric) (f := fun s z => uL s z * vL s z)
      (U := Set.Ioo a b) (t := t) isOpen_Ioo ht hgram (huL_sm.mul hvL_sm)
    have huL_slice : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ (uL t) :=
      (hu.sliceSmooth t ⟨ht.1.le, ht.2.le⟩).comp Φ.contMDiff
    have hvL_slice : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ (vL t) :=
      (hv.contMDiff t (hIoo_J ht)).comp Φ.contMDiff
    have hgreen := integral_smul_laplacian_sub_eq_zero_family
      (I := 𝓘(Real, E)) (M := BoundarylessLift I M) SL.family.metric hvL_slice huL_slice t
    let uM : C^∞⟮𝓘(Real, E), BoundarylessLift I M; 𝓘(Real, Real), Real⟯ := ⟨uL t, huL_slice⟩
    let vM : C^∞⟮𝓘(Real, E), BoundarylessLift I M; 𝓘(Real, Real), Real⟯ := ⟨vL t, hvL_slice⟩
    have hlap_u (z : BoundarylessLift I M) :
        laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z =
          ΔG (I := 𝓘(Real, E)) (SL.family.metric t) uM z :=
      laplacianAt_eq_delta (flowG (I := 𝓘(Real, E)) SL) t huL_slice rfl z
    have hlap_v (z : BoundarylessLift I M) :
        laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z =
          ΔG (I := 𝓘(Real, E)) (SL.family.metric t) vM z :=
      laplacianAt_eq_delta (flowG (I := 𝓘(Real, E)) SL) t hvL_slice rfl z
    have htrace (z : BoundarylessLift I M) :
        traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z = -2 * SL.scalar t z := by
      have hpde (y : BoundarylessLift I M) (w₁ w₂ : TangentSpace 𝓘(Real, E) y) :
          HasDerivAt (fun s => (SL.family.metric s).inner y w₁ w₂)
            (-2 * ricciTensor (I := 𝓘(Real, E)) (SL.family.metric t) y w₁ w₂) t := by
        have heq := (hSL.equation ⟨t, hreg ht⟩ y w₁ w₂).hasDerivAt
          (D.regular_mem_nhds (hreg ht))
        refine heq.congr_deriv ?_
        simp only [RicciAtFamily.toTensorField_apply, SolutionOn.ricciAt, SolutionFamily.ricciAt,
          SolutionOn.family_metric]
        rw [metricRicciAt_apply_eq_ricciTensor]
      have htr := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow SL.family.metric hpde z
      simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family_metric] using htr
    have huL_eq (z : BoundarylessLift I M) :
        HasDerivAt (fun s => uL s z)
          (laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z) t := by
      have heq := hu.equation t ht (Φ z)
      simp only [zero_mul, add_zero] at heq
      have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z =
          laplacianAt (I := I) (flowG (I := I) S) t (u t) (Φ z) := by
        unfold laplacianAt
        change
          laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
            (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (u t ∘ Φ) z =
          laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (u t) (Φ z)
        exact laplacian_pullbackCross (S.base.metric t) Φ
          ((hu.sliceSmooth t ⟨ht.1.le, ht.2.le⟩).contMDiffAt.of_le (by decide))
      rw [hlap]
      exact heq
    have hvL_eq (z : BoundarylessLift I M) :
        HasDerivAt (fun s => vL s z)
          (-laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z +
            SL.scalar t z * vL t z) t := by
      have heq := (hv.equation t (hIoo_J ht) (Φ z)).hasDerivAt
        (mem_nhds_iff.mpr ⟨Set.Ioo a b, hIoo_J, isOpen_Ioo, ht⟩)
      have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z =
          laplacianAt (I := I) (flowG (I := I) S) t (v t) (Φ z) := by
        unfold laplacianAt
        change
          laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
            (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (v t ∘ Φ) z =
          laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (v t) (Φ z)
        exact laplacian_pullbackCross (S.base.metric t) Φ
          ((hv.contMDiff t (hIoo_J ht)).contMDiffAt.of_le (by decide))
      have hsc : SL.scalar t z = S.scalar t (Φ z) := SolutionOn.pullback_scalar S Φ t z
      rw [hlap, hsc]
      exact heq
    have hzero :
        (∫ z, (deriv (fun s : Real => uL s z * vL s z) t +
            (1 / 2 : Real) * traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z *
              (uL t z * vL t z))
          ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
            SL.family.metric t) = 0 := by
      calc (∫ z, (deriv (fun s : Real => uL s z * vL s z) t +
              (1 / 2 : Real) * traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z *
                (uL t z * vL t z))
            ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
              SL.family.metric t)
          = ∫ z, (vL t z * ΔG (I := 𝓘(Real, E)) (SL.family.metric t) uM z -
              uL t z * ΔG (I := 𝓘(Real, E)) (SL.family.metric t) vM z)
            ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
              SL.family.metric t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            have hmul := ((huL_eq z).mul (hvL_eq z)).deriv
            change deriv (fun s : Real => uL s z * vL s z) t = _ at hmul
            rw [hmul, htrace z, hlap_u z, hlap_v z]
            ring
        _ = 0 := hgreen
    have hres := hvar.congr_deriv hzero
    simpa only [F, riemannianMeasureFamily_def, SolutionOn.family_metric] using hres
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst (t : Real) (ht : t ∈ Set.Ioo a b) : F t = F m :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hF_deriv s hs).deriv) ht hm
  have hlim_a : Tendsto F (𝓝[Set.Ioo a b] a) (𝓝 (F a)) :=
    (hF_cont a ⟨le_rfl, hlt.le⟩).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  have hlim_b : Tendsto F (𝓝[Set.Ioo a b] b) (𝓝 (F b)) :=
    (hF_cont b ⟨hlt.le, le_rfl⟩).mono_left (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
  have hne_a : (𝓝[Set.Ioo a b] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
  have hne_b : (𝓝[Set.Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  have hFa : F a = F m := tendsto_nhds_unique hlim_a
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hconst t ht).symm))
  have hFb : F b = F m := tendsto_nhds_unique hlim_b
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hconst t ht).symm))
  rw [← hF_eq a ⟨le_rfl, hlt.le⟩, ← hF_eq b ⟨hlt.le, le_rfl⟩, hFb, hFa]

end FixedManifold

end GenericTypeI.PendingPreview
