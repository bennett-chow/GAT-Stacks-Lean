/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelApproximation
import OriginalInitialActionSources

/-! # Whole-interval action on the original sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Full Laplacian and projected Hessian estimates without a lower
time cutoff. The spatial approximation is part of the conclusion. -/
def nativeUniformSublevelActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let q := SW.family.metric c
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W q
    let L := Lp ℝ 2 μ
    (∀ t, Measure.map (Subtype.val : W → M)
      (riemannianVolumeMeasure 𝓘(ℝ, E) W (SW.family.metric t)) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric t)).restrict (domain ρ l)) ∧
    ∃ (F : NativeSlabEvolution (c := c) SW hT) (P : L →L[ℝ] L),
      nativeForwardFixedVariation SW hT F ∧
      nativeForwardCoreVariation SW hT F ∧
      nativeForwardEndpointPairing SW hT F P ∧
      (∀ f h : L, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, P f x ≤ P h x) ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ f : L, ∃ V u w,
        nativeForwardHeatPath SW hT F V u ∧ nativeForwardBalance SW hT F V u ∧
        nativeForwardRepresentative SW hT (c := c) u w ∧
        nativeForwardAveragedEstimate SW hT (c := c) w ∧
        (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (S.family.metric (c - T + t)) ρ l (w t)) ∧
        nativeInitialAction SW hT F u w ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), nativeDirichletApproximation
          (S.family.metric (c - T + t)) ρ l (nativeSublevelLift W (w t))) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) →
          let g := fun t => S.family.metric (c - T + t)
          let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
          let η := fun t => (m t).restrict (domain ρ l)
          let ν := volume.restrict (Ioo 0 T)
          let U := fun t => nativeSublevelLift W (w t)
          let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
            tensorSq (g t) (ricciBilinear (g t)) x
          let J := fun t => ∫ x, C t x ∂m t
          (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧
            Integrable (C t) (m t)) →
          Integrable J ν →
          let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
            F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
          let h := fun t => SW.family.metric (c - T + t)
          let e := scalarMetricFamilyEnergy q h hb
          let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
          let ξ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) W (h t)
          let Z := fun t => ∫ x, laplacian (LeviCivita (h t)) (h t) (w t) x ^ 2 ∂ξ t
          ∀ z : TensorH1Compl q 0 0, f = scalarH1ToL2 q z →
            let A₀ := e t₀ z z + B ^ 2 * ∫ t, J t ∂ν
            Integrable Z ν ∧ (∫ t, Z t ∂ν) ≤ A₀ ∧
            nativeActionBound ν η
              (fun t => tensorSq (g t) (hermitianHessian (g t) (U t))) (A₀ / 2)) ∧
        nativeForwardPhysicalBalance SW hT F V u w ∧
        (∀ t ∈ Ioo 0 T, ∀ x : W,
          let g := SW.family.metric (c - T + t)
          HasDerivAt (fun r => w r x) (laplacian (LeviCivita g) g (w t) x) t) ∧
        u ⟨0, le_rfl, hT.le⟩ = f ∧ u ⟨T, hT.le, le_rfl⟩ = P f ∧ ‖V‖ ^ 2 ≤ A * ‖f‖ ^ 2 ∧
        ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x ∂μ, |u t x| ≤ B) ∧
          (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) W (SW.family.metric (c - T + t)), |u t x| ≤ B) ∧
          ((t : ℝ) ∈ Ioo 0 T → ∀ x, |w t x| ≤ B)

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Estimate both actions for the very same heat evolution.
The curvature contribution uses only the integral on the ambient manifold. -/
theorem native_uniform_sublevel_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeUniformSublevelActionContract S := by
  intro hS c T hT hKD ρ l hc hr W _σW SW q μ L
  have hsub : closure (W : Set M) ⊆ domain ρ l :=
    closure_minimal (fun x h => (show ρ x < l from h).le) hc.isClosed
  have hW : IsCompact (closure (W : Set M)) := hc.of_isClosed_subset isClosed_closure hsub
  refine ⟨fun t => (native_sublevel_volume (S.family.metric t) ρ l hr).2, ?_⟩
  obtain ⟨F, P, hv, hk, hP, hord, A, hA, hf⟩ :=
    native_dirichlet_initial_action S hS c T hT hKD W hW
  refine ⟨F, P, hv, hk, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, w, hp, hb, hw, _, _, _, _, _, ha, hinit, he, hd, he0, heT, hv', hb'⟩ := hf f
  have hj (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    native_sublevel_jets (S.family.metric (c - T + t)) ρ l hr (w t) (hw.2 t ht).1
  have hap : ∀ᵐ t ∂volume.restrict (Ioo 0 T), nativeDirichletApproximation
      (S.family.metric (c - T + t)) ρ l (nativeSublevelLift W (w t)) := by
    have hs : Ioo 0 T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ha.1,
      ae_restrict_of_ae_restrict_of_subset hs hp.2.1] with t ht hd hu
    let g := SW.family.metric (c - T + t)
    let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W g
    let pt := projIcc 0 T hT.le
    have hmt := F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1.le, by linarith [ht.2]⟩
    let J := scalarH1MetricEquiv q g hmt
    have hu' : w t =ᵐ[ν] scalarH1ToL2 g (J (V t)) := by
      have h : w t =ᵐ[ν] u (pt t) := (hw.2 t ht).2.2.1
      change u (pt t) = scalarH1ToL2 q (V t) at hu
      rw [hu] at h
      exact h.trans (scalarH1MetricEquiv_ae q g hmt (V t)).2.symm
    apply native_sublevel_approximation (S.family.metric (c - T + t)) ρ l hc hr
    exact native_sublevel_trace (S.family.metric (c - T + t)) ρ l hr (w t)
      (J (V t)) (hw.2 t ht).1 hu' hd
  refine ⟨V, u, w, hp, hb, hw, ha, hj, hinit, hap, ?_, he, hd, he0, heT, hv', hb'⟩
  intro B hB hfb g m η ν U C J ht hJ hm h e t₀ ξ Z z hz₀ A₀
  let D₁ := fun t => ∫ x, (2 * ricciTensor (h t) x (gradFun (h t) (w t) x)
    (gradFun (h t) (w t) x) - metricScalarAt (h t) x * normGradSqFun (h t) (w t) x) ∂ξ t
  let H := fun t => tensorSq (g t) (hermitianHessian (g t) (U t))
  have hs : ∀ᵐ t ∂ν, (0 ≤ B ^ 2 * J t ∧ D₁ t ≤ Z t + B ^ 2 * J t) ∧
      Integrable (H t) (η t) ∧ 2 * (∫ x, H t x ∂η t) ≤ Z t := by
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioo, hap] with t hty hti hap'
    obtain ⟨hkg, hl, hci⟩ := hty
    obtain ⟨hi, hi', v, hvv, he', hj', hh, hz'⟩ := hap'
    have hjt := hj t hti
    have hbound : ∀ x, |w t x| ≤ B := (hb' B hB hfb ⟨t, hti.1.le, hti.2.le⟩).2.2 hti
    have hbu : ∀ᵐ x ∂η t, |U t x| ≤ B := by
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ W
      · exact le_trans (congrArg abs (hjt.1 ⟨x, hx⟩).1).le (hbound ⟨x, hx⟩)
      change |nativeSublevelLift (nativeStrictSublevel ρ l) (w t) x| ≤ B
      rw [hjt.2.1 x hx, abs_zero]
      exact hB
    obtain ⟨_, hH, _, hh', hw'⟩ :=
      native_weak_dirichlet_variation (g t) hkg ρ l hc (U t) v hi he' hj' hr hl hvv hh hi' hz'
        B hbu
    have hwq := (hjt.2.2 (fun _ _ d r y _ => 2 * y - r * d)).2.2
    have hzq := (hjt.2.2 (fun _ _ _ _ _ y => y ^ 2)).2.2
    have hcn (x : M) : 0 ≤ C t x :=
      add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg _ _ _)
    have hcost : (∫ x, C t x ∂η t) ≤ J t :=
      setIntegral_le_integral hci (Eventually.of_forall hcn)
    refine ⟨⟨mul_nonneg (sq_nonneg B) (integral_nonneg hcn), ?_⟩, hH, hh'.trans hzq.le⟩
    exact hwq.ge.trans ((le_abs_self _).trans (hw'.trans
      (add_le_add hzq.le (mul_le_mul_of_nonneg_left hcost (sq_nonneg B)))))
  obtain ⟨hiZ, hest⟩ := hinit z (he0.trans hz₀)
  have hz := hest (fun t => B ^ 2 * J t) (hJ.const_mul _) (hs.mono fun _ hx => hx.1)
  rw [integral_const_mul] at hz
  refine ⟨hiZ, hz, fun t => Z t / 2, hiZ.div_const 2, ?_, ?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hz zero_le_two
  filter_upwards [hs] with t hts
  refine ⟨hts.2.1, ae_of_all _ fun _ => tensorSq_nonneg _ _ _, ?_⟩
  rw [le_div_iff₀ zero_lt_two, mul_comm]
  exact hts.2.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_uniform_sublevel_action))

end DifferentialGeometry.PDE.RicciFlow
end
