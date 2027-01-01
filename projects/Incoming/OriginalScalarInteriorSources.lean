/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNormalizedChartSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarInteriorRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarSpacetime
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace MovingForcingConsumers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private canonicalContractionApplication from OriginalInverseMassContractionSources
open private canonicalGeneratorForcingApplication from OriginalGeneratorForcingSources

open private canonicalChartGreenApplication from OriginalChartGreenSources

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open private canonicalScalarChartSpacetimeApplication from OriginalScalarChartSources

open private canonicalScalarNormalizedChartApplication from OriginalNormalizedChartSources

private def interiorScalarEquation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (v : timeL2 (TensorH1Compl q 0 0) T)
    (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T)
    (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : ℝ) (O₀ : Set Eucl) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let ν := timeMeasure T
  let μO := (volume : Measure Eucl).restrict O
  let μ := ν.prod μO
  let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
  let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  let σ := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
  let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
  let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((P i).compLpL 2 ν v)
  let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
  ∃ G : Lp ℝ 2 μ,
    ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      ∃ Dt : Lp ℝ 2 μ₀,
        (G =ᵐ[μ] fun p => F p - σ p * U p) ∧
        (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), _root_.DeGiorgi.HasWeakPartialDeriv j
          (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), MemWkp 2 2 (fun y => U (t, y)) O₀) ∧
        (Dt =ᵐ[μ₀] fun p => (ρ p)⁻¹ *
          (∑ i, ∑ j, (A i j p * Hess i j p +
            fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) *
              DU i p)) + G p) ∧
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O₀ →
          Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ₀ ∧
          Integrable (fun p => Dt p * φ p) μ₀ ∧
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, Dt p * φ p ∂μ₀

/-- Native normalized scalar and forcing belong to the same canonical vector row. -/
private def canonicalScalarInteriorApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (ξ : V.val → ℝ) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ), HasCompactSupport ξ →
    ∃ (B : ℝ) (hB : 0 ≤ B)
      (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV ξ x) (gradFun qV ξ x)) ≤ B),
    ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ x, X.val x = gradFun qV ξ x) ∧
    ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
    ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ r x, (Γ r).val x = Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
    ∃ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ ∧
      tsupport χ ⊆ (V.val : Set M) ∧
      (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) ∧
    ∃ (Aχ : ℝ) (hAχ : 0 ≤ Aχ) (haχ : ∀ x, |χ x| ≤ Aχ),
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
    ∃ v : timeL2 (TensorH1Compl qV 0 0) T,
    ∃ Y : timeL2 (TensorH1Compl qV 1 0) T,
    ∃ f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
      (‖v‖ ^ 2 + ‖Y‖ ^ 2 + ‖f‖ ^ 2 ≤ N) ∧
      ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
        fun r => vectorL2Mul qV (fun x : V.val => χ x)
          (hχ.comp contMDiff_subtype_val) Aχ hAχ (fun x => haχ x)
            (hc.choose V Z (pt r))) ∧
      (∀ᵐ r ∂timeMeasure T,
        (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
          fun x => riemannianVolumeDensity (g (pr r)) qV x *
            vectorL2GradientContraction qV ξ hξ B hB hb (hc.choose V Z (pt r)) x) ∧
        (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
          fun x => riemannianVolumeDensity (g (pr r)) qV x *
            vectorL2GradientContraction qV ξ hξ B hB hb (hc.choose V Z (pt r)) x)) ∧
      (∀ᵐ r ∂timeMeasure T,
        let A := (vector_adjoint_compact_generator (g (pr r))
          (F.ricciBound (pr r) (pr r).property)
          (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose
        let Force := (compact_vector_first_order_forcing
          (g (pr r)) (Γ (pt r)) A).choose_spec.2.choose
        let Ht := vectorH1MetricEquiv qV (g (pr r))
          (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
        (f r =ᵐ[riemannianVolumeMeasure I V.val qV] Force (Ht (Y r))) ∧
        (f r =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))] Force (Ht (Y r)))) ∧
      (∀ (J : Set ℝ), IsOpen J → ∀ φ : ℝ × V.val → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set V.val)) →
        ∀ K : Set V.val, IsCompact K →
          (∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K) → Icc (0 : ℝ) T ⊆ J →
          (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
          let R := fun r : ℝ =>
            (∫ x, scalarH1ToL2 qV (v r) x * deriv (fun s => φ (s, x)) (pt r)
              ∂riemannianVolumeMeasure I V.val (g (pr r))) +
            (∫ x, scalarH1ToL2 qV (v r) x *
              Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g (pr r)))
                (g (pr r)) (fun y => φ (pt r, y)) x
              ∂riemannianVolumeMeasure I V.val (g (pr r))) +
            (∫ x, f r x * φ (pt r, x) ∂riemannianVolumeMeasure I V.val (g (pr r)))
          IntervalIntegrable R volume 0 T ∧ ∫ r in (0 : ℝ)..T, R r = 0) ∧
      ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
        (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
        ∀ (a b : ℝ), 0 < a → a < b → b < T →
        ∀ (O₀ : Set Eucl), IsOpen O₀ → closure O₀ ⊆ Ω →
          interiorScalarEquation (solutionOnRestrictOpen S V.val) qV (c := c)
            v f α hΩ hΩc hΩs a b O₀

set_option maxHeartbeats 4800000 in
-- Retained completed default-limit failure for this canonical-witness consumer.
private theorem interior_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsc : nativeCanonicalScalarSpacetimeContract S k hT ht) :
    canonicalScalarInteriorApplication S k hT ht := by
  classical
  unfold canonicalScalarInteriorApplication
  intro q O _σ Test hc pt pr V qV g ξ hξ hξc
  have hlocal := hsc V ξ hξ hξc
  rcases hlocal with ⟨B, hlocal⟩
  rcases hlocal with ⟨hB, hlocal⟩
  rcases hlocal with ⟨hb, hrest⟩
  rcases hrest with ⟨X, hX, hrest⟩
  rcases hrest with ⟨F, hrest⟩
  rcases hrest with ⟨Γ, hΓ, hrest⟩
  rcases hrest with ⟨χ, hχ, hχc, hχs, hχn, hrest⟩
  rcases hrest with ⟨Aχ, hAχ, haχ, hrest⟩
  rcases hrest with ⟨N, hN, hZ⟩
  refine ⟨B, hB, hb, X, hX, F, Γ, hΓ, χ, hχ, hχc, hχs, hχn, Aχ, hAχ, haχ, N, hN, ?_⟩
  intro Z
  obtain ⟨v, Y, f, hnorm, hY, hv, hf, hw⟩ := hZ Z
  refine ⟨v, Y, f, hnorm, hY, hv, hf, hw, ?_⟩
  intro α Ω hΩ hΩc hΩs a b h0a hab hbT O₀ hO₀ hO₀O
  have htest : nativeScalarSpacetimeTesting qV (fun r => g (c - r)) hT v f := by
    intro φ hφ hφc hφ0 hφT
    let K := Prod.snd '' tsupport φ
    have hK : IsCompact K := hφc.image continuous_snd
    have hsupp : ∀ r ∈ (univ : Set ℝ), tsupport (fun x => φ (r, x)) ⊆ K := by
      intro r _ x hx
      exact ⟨(r, x), tsupport_comp_subset_preimage φ
        (continuous_const.prodMk continuous_id) hx, rfl⟩
    exact hw univ isOpen_univ φ hφ.contMDiffOn K hK hsupp (subset_univ _)
      hφ0 hφT
  have hchart := native_reversed_scalar_interior_regularity
    (solutionOnRestrictOpen S V.val) (isSolutionOn_restrictOpen S hS V.val) qV hT hreg
    (fun r hr => F.metricBound (c - r)
      ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩) α hΩ hΩc hΩs
    a b h0a hab hbT O₀ hO₀ hO₀O
  obtain ⟨Nchart, hNchart, hdata⟩ := hchart
  obtain ⟨G, Hess, Dt, hbound, hG, hWeak, hW, hDt, hTests⟩ := hdata v f htest
  exact ⟨G, Hess, Dt, hG, hWeak, hW, hDt, hTests⟩

theorem original_unit_sources_reversed_scalar_interior {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
        nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw ∧
        canonicalContractionApplication S k hT ht ∧
        canonicalGeneratorForcingApplication S k hT ht ∧
        canonicalChartGreenApplication (c := c) S hT ∧
        nativeCanonicalScalarSpacetimeContract S k hT ht ∧
        canonicalScalarChartSpacetimeApplication S k hT ht ∧
        canonicalScalarNormalizedChartApplication S k hT ht ∧
        canonicalScalarInteriorApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_reversed_chart_normalization S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart,
    hnorm, interior_on_canonical_row S hS k hT hreg ht hsc⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_reversed_scalar_interior))
end MovingForcingConsumers
