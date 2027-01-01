/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelCost
import OriginalSublevelHeatJetsSources

/-! # Heat on the actual open sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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

/-- Interior Hermitian action on the same path, conditional on spatial approximation. -/
def nativeSublevelHeatActionContract {D : RealTimeInterval}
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
        (∀ (K V₀ B : ℝ), 0 ≤ K → 0 ≤ V₀ → 0 ≤ B → (∀ᵐ x ∂μ, |f x| ≤ B) →
          let g := fun t => S.family.metric (c - T + t)
          let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
          let η := fun t => (m t).restrict (domain ρ l)
          let ν := volume.restrict (Ioo 0 T)
          let U := fun t => nativeSublevelLift W (w t)
          let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
            tensorSq (g t) (ricciBilinear (g t)) x
          let J := fun t => ∫ x, C t x ∂m t
          (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧
            IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V₀ ∧ Integrable (C t) (m t) ∧
            (∀ᵐ x ∂η t, -K ≤ metricScalarAt (g t) x) ∧
            nativeDirichletApproximation (g t) ρ l (U t)) →
          Integrable J ν →
          ∀ a b : ℝ, 0 < a → a < b → b < T →
            nativeActionBound (volume.restrict (Icc a b)) η
              (fun t => tensorSq (g t) (hermitianHessian (g t) (U t)))
              (((1 + K * T) * (V₀ * B ^ 2) / 2 / a + B ^ 2 * ∫ t, J t ∂ν) / 2)) ∧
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

private lemma action_on_window {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (c T : ℝ) (hT : 0 < T)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hd : IsCompact (domain ρ l))
    (hr : RegularLevel (E := E) ρ l) :
    let W := nativeStrictSublevel ρ l
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let SW := solutionOnRestrictOpen S W
    ∀ w : ℝ → W → ℝ, nativeForwardAveragedEstimate SW hT (c := c) w →
      (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (S.family.metric (c - T + t)) ρ l (w t)) →
      ∀ (K V₀ B : ℝ), 0 ≤ K → 0 ≤ V₀ → 0 ≤ B →
        (∀ t ∈ Ioo 0 T, ∀ x, |w t x| ≤ B) →
          let g := fun t => S.family.metric (c - T + t)
          let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
          let η := fun t => (m t).restrict (domain ρ l)
          let ν := volume.restrict (Ioo 0 T)
          let U := fun t => nativeSublevelLift W (w t)
          let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
            tensorSq (g t) (ricciBilinear (g t)) x
          let J := fun t => ∫ x, C t x ∂m t
          (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧
            IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V₀ ∧ Integrable (C t) (m t) ∧
            (∀ᵐ x ∂η t, -K ≤ metricScalarAt (g t) x) ∧
            nativeDirichletApproximation (g t) ρ l (U t)) →
          Integrable J ν →
          ∀ a b : ℝ, 0 < a → a < b → b < T →
            nativeActionBound (volume.restrict (Icc a b)) η
              (fun t => tensorSq (g t) (hermitianHessian (g t) (U t)))
              (((1 + K * T) * (V₀ * B ^ 2) / 2 / a + B ^ 2 * ∫ t, J t ∂ν) / 2) := by
  intro W _σW SW w hav hj K V₀ B hk hv hB hbound g m η ν U C J ht hJ a b ha hab hb
  let h := fun t => SW.family.metric (c - T + t)
  let ξ := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) W (h t)
  let Y := fun t => ∫ x, w t x ^ 2 ∂ξ t
  let R := fun t => ∫ x, metricScalarAt (h t) x * w t x ^ 2 ∂ξ t
  let D₁ := fun t => ∫ x, (2 * ricciTensor (h t) x (gradFun (h t) (w t) x)
    (gradFun (h t) (w t) x) - metricScalarAt (h t) x * normGradSqFun (h t) (w t) x) ∂ξ t
  let z := fun t => ∫ x, laplacian (LeviCivita (h t)) (h t) (w t) x ^ 2 ∂ξ t
  let H := fun t => tensorSq (g t) (hermitianHessian (g t) (U t))
  have hs : ∀ᵐ t ∂ν, (Y t ≤ V₀ * B ^ 2 ∧ -K * Y t ≤ R t) ∧
      (0 ≤ B ^ 2 * J t ∧ D₁ t ≤ z t + B ^ 2 * J t) ∧
      Integrable (H t) (η t) ∧ 2 * (∫ x, H t x ∂η t) ≤ z t := by
    filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with t hty hti
    obtain ⟨hkg, hl, hfin, hvol, hci, hR, hi, hi', v, hv', he, hj', hh, hz'⟩ := hty
    obtain ⟨hbu, hy, hu, _, hcost, hw, hz⟩ :=
      native_sublevel_cost (g t) ρ l hr (w t) K V₀ B (hj t hti) hfin hvol hci hR hB
        (hbound t hti)
    obtain ⟨_, hH, _, hh', hw'⟩ :=
      native_weak_dirichlet_variation (g t) hkg ρ l hd (U t) v hi he hj' hr hl hv' hh hi' hz'
        B hbu
    have hjp : 0 ≤ J t := integral_nonneg fun _ =>
      add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg _ _ _)
    refine ⟨⟨hy, hu⟩, ⟨mul_nonneg (sq_nonneg B) hjp, ?_⟩, hH, hh'.trans hz.le⟩
    exact hw.ge.trans ((le_abs_self _).trans (hw'.trans
      (add_le_add hz.le (mul_le_mul_of_nonneg_left hcost (sq_nonneg B)))))
  obtain ⟨_, hi, he⟩ := hav
  have hz := (he K (V₀ * B ^ 2) hk (mul_nonneg hv (sq_nonneg B))
    (hs.mono fun _ hx => hx.1)).2 (fun t => B ^ 2 * J t) (hJ.const_mul _)
      (hs.mono fun _ hx => hx.2.1) a b ha hab hb
  refine ⟨fun t => z t / 2, (hi a b ha hab hb).div_const 2, ?_, ?_⟩
  · rw [integral_div]
    rw [integral_const_mul] at hz
    exact div_le_div_of_nonneg_right hz zero_le_two
  have hsub : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Ioo ha hb) le_rfl
  filter_upwards [ae_mono hsub hs] with t hts
  refine ⟨hts.2.2.1, ae_of_all _ fun _ => tensorSq_nonneg _ _ _, ?_⟩
  rw [le_div_iff₀ zero_lt_two, mul_comm]
  exact hts.2.2.2

/-- Use the same interior solution at every window, including its endpoint pairing. -/
theorem native_sublevel_heat_action {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeSublevelHeatActionContract S := by
  intro hS c T hT hKD ρ l hc hr W _σW SW q μ L
  obtain ⟨hm, F, P, hv, hk, hP, hord, A, hA, hf⟩ :=
    native_sublevel_heat_jets S hS c T hT hKD ρ l hc hr
  refine ⟨hm, F, P, hv, hk, hP, hord, A, hA, ?_⟩
  intro f
  obtain ⟨V, u, w, hp, hb, hw, ha, hj, he⟩ := hf f
  refine ⟨V, u, w, hp, hb, hw, ha, hj, ?_, he⟩
  intro K V₀ B hK hV hB hfb
  refine action_on_window S c T hT ρ l hc hr w ha hj K V₀ B hK hV hB ?_
  intro t ht
  exact (he.2.2.2.2.2 B hB hfb ⟨t, ht.1.le, ht.2.le⟩).2.2 ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms action_on_window))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_sublevel_heat_action))

end DifferentialGeometry.PDE.RicciFlow
end
