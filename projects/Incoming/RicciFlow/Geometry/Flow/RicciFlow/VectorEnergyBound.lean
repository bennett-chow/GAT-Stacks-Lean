/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorContinuousEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.EnergyDissipationGronwall

/-! # Quantitative native vector energy and covariant dissipation -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

theorem exists_native_vector_energy_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let e := vectorMetricFamilyEnergy q g hb hA
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
      ∃ W : timeL2 (TensorH1Compl q 1 0) T, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (W t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (W t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          ∃ v : Icc (0 : ℝ) T → TensorL2 1 0 q,
            (fun t => v (pt t)) =ᵐ[ν] (fun t => j (W t)) ∧
            (∀ t z, vectorL2FamilyMass q g hb t (v t) (j z) = p.toFun t z) ∧
            Continuous v ∧ v ⟨0, le_rfl, hT.le⟩ = u ∧
            Integrable (fun t => e (pt t) (W t) (W t)) ν ∧
            (∀ t : Icc (0 : ℝ) T,
              ‖F t (v t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (W r) (W r)) ≤
                ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ)))
 := by
  intro q g ν pt m f j F e
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hreg hKR hKS
  obtain ⟨L, hL, hbd⟩ := vectorMetricFamilyForms_bound q g hb hA hR hSc hKR hKS
  have hec (a b : TensorH1Compl q 1 0) : Continuous (fun t => e t a b) := by
    have hh := hc.2.1.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
    exact hh
  have heb (t : Icc (0 : ℝ) T) : ‖e t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  obtain ⟨A, hA1, hw⟩ := exists_native_vector_continuous_energy S hS hT hKR hKS
    hreg hb hA hR hSc
  refine ⟨A, hA1, fun u => ?_⟩
  obtain ⟨W, hW, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique, v, hva, hvp, hvc, hvw, hve, hv0, hvt, hvtr, hvu,
    hcont, heq⟩ := hw u
  let d := fun t => e (pt t) (W t) (W t)
  have hId : Integrable d ν := integrable_bilinear_of_apply_aestronglyMeasurable
    (fun t => e (pt t))
    (fun a b => ((hec a b).comp (continuous_projIcc (h := hT.le))).aestronglyMeasurable)
    (ae_of_all _ fun t => heb (pt t)) (Lp.memLp W) (Lp.memLp W)
  have hd0 : ∀ᵐ t ∂ν, 0 ≤ d t := ae_of_all _ fun t =>
    (vectorH1Energy_self (g (pt t))
      (vectorH1MetricEquiv q (g (pt t)) (hb (pt t) (pt t).property)
        (hA (pt t) (pt t).property) (W t))).1
  let Rate := fun t => -2 * d t - vectorL2ScalarForm (g (pt t)) (hSc (pt t) (pt t).property)
    (F (pt t) (j (W t))) (F (pt t) (j (W t)))
  have hrate : ∀ᵐ t ∂ν, Rate t + 2 * d t ≤ KS * EE t := by
    filter_upwards [hEA] with t ht
    have hs := (abs_le.mp (vectorL2ScalarForm_bound (g (pt t))
      (hSc (pt t) (pt t).property) (F (pt t) (j (W t))) (F (pt t) (j (W t))))).1
    have hm : m (pt t) (W t) (W t) = ‖F (pt t) (j (W t))‖ ^ 2 := by
      rw [← vectorL2FamilyMass_h1 q g hb hA]
      change ⟪F (pt t) (j (W t)), F (pt t) (j (W t))⟫_ℝ = _
      exact real_inner_self_eq_norm_sq _
    change EE t = m (pt t) (W t) (W t) at ht
    rw [ht, hm]
    dsimp only [Rate]
    nlinarith
  have hbound := energy_and_dissipation_le_exp hT hKS EE d Rate hEC hId hIR hd0 hrate
    (fun t ht => hFTC 0 ⟨le_rfl, hT.le⟩ t ht)
  refine ⟨W, hW, p, hp, hd, hp0, v, hva, hvp, hcont, hv0, hId, fun t => ?_⟩
  have hh := hbound t t.property
  rw [hE0, ← heq t] at hh
  exact hh

end DifferentialGeometry.PDE.RicciFlow
