/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassStrongInitialTrace

/-! # Native all-clock vector representative and strong initial trace -/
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

theorem exists_native_vector_strong_initial_trace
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
          let Energy := fun t => m (pt t) (W t) (W t)
          let Rate := fun t => -2 * e (pt t) (W t) (W t) -
            vectorL2ScalarForm (g (pt t)) (hSc (pt t) (pt t).property)
              (F (pt t) (j (W t))) (F (pt t) (j (W t)))
          Integrable Energy ν ∧ Integrable Rate ν ∧
          ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
            ContinuousOn E (Icc 0 T) ∧ E =ᵐ[ν] Energy ∧ E 0 = ‖u‖ ^ 2 ∧
            (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t) ∧
            (∀ᵐ t ∂ν, HasDerivAt E (Rate t) t) ∧
            (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
              E t - E s = ∫ r in s..t, Rate r) ∧
            (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
              Integrable (fun r => deriv η r * Energy r + η r * Rate r) ν ∧
              (∫ r, deriv η r * Energy r + η r * Rate r ∂ν) = η T * E T - η 0 * ‖u‖ ^ 2) ∧
            (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[ν] Energy → EqOn z E (Icc 0 T)) ∧
            ∃ v : Icc (0 : ℝ) T → TensorL2 1 0 q,
              (fun t => v (pt t)) =ᵐ[ν] (fun t => j (W t)) ∧
              (∀ t z, vectorL2FamilyMass q g hb t (v t) (j z) = p.toFun t z) ∧
              (∀ b, Continuous (fun t => vectorL2FamilyMass q g hb t (v t) b)) ∧
              (∀ b, Continuous (fun t => ⟪v t, b⟫_ℝ)) ∧
              (∀ t, ‖F t (v t)‖ ^ 2 ≤ E t) ∧
              v ⟨0, le_rfl, hT.le⟩ = u ∧
              Tendsto v (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 u) ∧
              Tendsto (fun t => v (pt t)) (𝓝[Icc 0 T] 0) (𝓝 u) ∧
              (∀ w : Icc (0 : ℝ) T → TensorL2 1 0 q,
                (∀ t z, vectorL2FamilyMass q g hb t (w t) (j z) = p.toFun t z) → w = v)
 := by
  intro q g ν pt m f j F e
  let J := vectorL2FamilyMass q g hb
  have hv := reversed_vectorL2FamilyMass_variation S hS hT hKR hKS hreg hb hR hSc
  dsimp only at hv
  obtain ⟨L, hL, hbd⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  obtain ⟨LJ, hLJ, hLip⟩ := hv.2.2
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨LJ, zero_le_one.trans hLJ⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hzero (a b : TensorL2 1 0 q) : J ⟨0, le_rfl, hT.le⟩ a b = ⟪a, b⟫_ℝ := by
    refine (denseRange_compactTangentTensorL2 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    refine (denseRange_compactTangentTensorL2 q).induction_on b
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    rw [(vectorL2FamilyMass_core q g hb hR hSc ⟨0, le_rfl, hT.le⟩ U V).2.2.1]
    have hh : ⟪(compactTangentTensorEquiv q U : TensorL2 1 0 q),
        (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
        ∫ x, q.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M q :=
      inner_vectorCoreToTensor q (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U V
    rw [hh]
    simp only [g, sub_zero, q]
  have hsame (t : Icc (0 : ℝ) T) (a b : TensorH1Compl q 1 0) :
      J t (j a) (j b) = m t a b := vectorL2FamilyMass_h1 q g hb hA t a b
  obtain ⟨A, hA1, hw⟩ := exists_native_vector_energy S hS hT hKR hKS hreg hb hA hR hSc
  refine ⟨A, hA1, fun u => ?_⟩
  obtain ⟨W, hW, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique⟩ := hw u
  refine ⟨W, hW, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique, ?_⟩
  have hmass : p.toFun =ᵐ[ν] (fun t => (J (pt t) (j (W t))).comp j) := by
    filter_upwards [hp] with t ht
    rw [ht]
    ext b
    exact (hsame (pt t) (W t) b).symm
  have henergy : EE =ᵐ[ν] (fun t => J (pt t) (j (W t)) (j (W t))) := by
    filter_upwards [hEA] with t ht
    exact ht.trans (hsame (pt t) (W t) (W t)).symm
  have hpz : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ u).comp j := by
    rw [p.toFun_zero, hp0]
    ext b
    exact (hzero u (j b)).symm
  have hEz : EE 0 = J ⟨0, le_rfl, hT.le⟩ u u := by
    rw [hE0, hzero, real_inner_self_eq_norm_sq]
  have hsym (t : Icc (0 : ℝ) T) (a b : TensorL2 1 0 q) : J t a b = J t b a :=
    (hbd t a b).2.2.2.1
  have hco (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q) : L⁻¹ * ‖a‖ ^ 2 ≤ J t a a :=
    (hbd t a a).2.2.1
  obtain ⟨v, hva, hvp, hvc, hvw, hve, hv0, hvt, hvtr, hvu⟩ :=
    moving_mass_strong_initial_trace hT j (denseRange_vectorH1ToL2 q) J hJ hsym
      (inv_pos.mpr (zero_lt_one.trans_le hL)) hco W p hmass u hpz EE hEC henergy hEz
  refine ⟨v, hva, hvp, hvc, hvw, ?_, hv0, hvt, hvtr, hvu⟩
  intro t
  have hh := hve t
  change ⟪F t (v t), F t (v t)⟫_ℝ ≤ EE t at hh
  simpa only [real_inner_self_eq_norm_sq] using hh

end DifferentialGeometry.PDE.RicciFlow
