/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalSpacetimeEquationSources
import RicciFlow.Analysis.Sobolev.VectorInverseMassContraction
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace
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

open private contraction_core from RicciFlow.Analysis.Sobolev.VectorInverseMassContraction
open private contraction_cutoff from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorScalarH1

private lemma gradient_contraction_eq (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : ∀ x, X.val x = gradFun q φ x) (a : TensorL2 1 0 q) :
    (compact_tensor_l2_contraction q 1 0 (compactTangentTensorEquiv q X)).2.choose a =
      vectorL2GradientContraction q φ hφ B hB hb a := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  apply Lp.ext
  have he := (memLp_compactTangent_contraction q φ hφ U).coeFn_toLp
  rw [← vectorL2GradientContraction_core q φ hφ B hB hb U] at he
  filter_upwards [contraction_core q X U, he] with x hx he
  rw [hx, he, hX x]

set_option maxHeartbeats 1200000 in
-- Retained completed default exhaustion normalizing the native H1 transports.
private lemma normalized_h1_contraction (q h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hconn : VectorConnectionBound q h K)
    (φ χ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hgrad : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (ha : ∀ x, |χ x| ≤ A) (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (X Γ : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : ∀ x, X.val x = gradFun q φ x)
    (hΓ : ∀ x, Γ.val x = Pro.MovingMass.vecCoefficient h q x (X.val x))
    (a : TensorL2 1 0 q) (Y : TensorH1Compl q 1 0) (v : TensorH1Compl q 0 0)
    (hY : TensorH1ComplToTensorL2 q 1 0 Y = vectorL2Mul q χ hχ A hA ha a)
    (hv : scalarH1ToL2 q v =ᵐ[riemannianVolumeMeasure I M h]
      fun x => riemannianVolumeDensity h q x *
        vectorL2GradientContraction q φ hφ B hB hgrad a x) :
    (compact_tensor_l2_contraction h 1 0 (compactTangentTensorEquiv h Γ)).2.choose
      (TensorH1ComplToTensorL2 h 1 0 (vectorH1MetricEquiv q h hb hconn Y)) =
      scalarH1ToL2 h (scalarH1MetricEquiv q h hb v) := by
  have hp := congrArg (fun L : TensorH1Compl q 1 0 →L[ℝ] TensorL2 1 0 h => L Y)
    (vectorH1MetricEquiv_toL2 q h hb hconn)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hp
  rw [hp]
  apply Lp.ext
  have hc := (vector_inverse_mass_contraction q h hb X Γ hΓ
    (TensorH1ComplToTensorL2 q 1 0 Y)).1
  have hg := gradient_contraction_eq q φ hφ B hB hgrad X hX
    (TensorH1ComplToTensorL2 q 1 0 Y)
  have hcut := contraction_cutoff q φ χ hφ hχ B A hB hA hgrad ha hone a
  have hga := hg.trans ((congrArg (vectorL2GradientContraction q φ hφ B hB hgrad) hY).trans hcut)
  rw [hga] at hc
  exact hc.trans (((scalarH1MetricEquiv_ae q h hb v).2).trans hv).symm


open private normalizedComponentApplication normalization_on_canonical_row from
  OriginalScalarNormalizationSources
open private coreOfCompactField from RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Identify the actual physical contraction of each canonical cutoff realization. -/
private def canonicalContractionApplication {D : RealTimeInterval}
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
    ∀ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
    ∀ (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ), HasCompactSupport φ →
      ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        (∀ x, X.val x = gradFun qV φ x) ∧
      ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        (∀ r x, (Γ r).val x = Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
        compactVectorTimeH1Contract qV Γ hT ∧
      ∃ (B : ℝ) (hB : 0 ≤ B)
        (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV φ x) (gradFun qV φ x)) ≤ B),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
        let u := fun r => vectorL2GradientContraction qV φ hφ B hB hb
          (hc.choose V Z (pt r))
        ∃! v : timeL2 (TensorH1Compl qV 0 0) T,
          ‖v‖ ^ 2 ≤ N ∧
          (∀ᵐ r ∂timeMeasure T,
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x) ∧
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (c - pt r))]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x)) ∧
          ∀ (ψ : V.val → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
            (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |ψ x| ≤ A),
            (∀ x ∈ tsupport φ, ψ x = 1) →
            ∀ Y : ℝ → TensorH1Compl qV 1 0,
              ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
                fun r => vectorL2Mul qV ψ hψ A hA ha (hc.choose V Z (pt r))) →
            ∀ᵐ r ∂timeMeasure T,
              (compact_tensor_l2_contraction (g (pr r)) 1 0
                (compactTangentTensorEquiv (g (pr r)) (Γ (pt r)))).2.choose
                (TensorH1ComplToTensorL2 (g (pr r)) 1 0
                  (vectorH1MetricEquiv qV (g (pr r)) (F.metricBound (pr r) (pr r).property)
                    (F.connectionBound (pr r) (pr r).property) (Y r))) =
                scalarH1ToL2 (g (pr r))
                  (scalarH1MetricEquiv qV (g (pr r)) (F.metricBound (pr r) (pr r).property)
                    (v r))

set_option maxHeartbeats 1200000 in
-- Retained completed default whnf exhaustion in the original canonical application.
private theorem contraction_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    canonicalContractionApplication S k hT ht := by
  unfold canonicalContractionApplication
  intro q O _σO Test hc pt pr V qV g F φ hφ hcφ
  have hgradc : HasCompactSupport (gradFun qV φ) :=
    hcφ.of_isClosed_subset isClosed_closure
      (closure_minimal (support_gradFun_subset qV φ) isClosed_closure)
  let X := coreOfCompactField (gradFun qV φ) (gradG qV ⟨φ, hφ⟩).contMDiff hgradc
  have hX (x : V.val) : X.val x = gradFun qV φ x := rfl
  have hJD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hm : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hm
  have hΓdata := exists_vectorInverseMass_time_test qV g
    (isSolutionOn_restrictOpen S hS V.val).smoothMetric hT hJD F.metricBound X
  let Γ := hΓdata.choose
  have hΓ := hΓdata.choose_spec.1
  have htΓ := hΓdata.choose_spec.2.2.1
  have hn0 := normalization_on_canonical_row S hS k hT hreg ht hw V φ hφ hcφ
  let B := hn0.choose
  have hB := hn0.choose_spec.choose
  have hb := hn0.choose_spec.choose_spec.choose
  let N := hn0.choose_spec.choose_spec.choose_spec.choose
  have hN := hn0.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hn := hn0.choose_spec.choose_spec.choose_spec.choose_spec.2
  refine ⟨X, hX, Γ, hΓ, htΓ, B, hB, hb, N, hN, ?_⟩
  intro Z u
  let v := (hn Z).choose
  have hv := (hn Z).choose_spec.1
  have huniq := (hn Z).choose_spec.2
  refine ⟨v, ⟨hv.1, hv.2, ?_⟩, ?_⟩
  · intro ψ hψ A hA ha hone Y hY
    filter_upwards [hv.2, hY] with r hr hyr
    exact normalized_h1_contraction qV (g (pr r))
      (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
      φ ψ hφ hψ B A hB hA hb ha hone X (Γ (pt r)) hX (hΓ (pt r))
      (hc.choose V Z (pt r)) (Y r) (v r) hyr hr.2
  · intro v' hv'
    exact huniq v' ⟨hv'.1, hv'.2.1⟩

theorem original_unit_sources_inverse_mass_contraction {D : RealTimeInterval}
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
        canonicalContractionApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_spacetime_equation S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he⟩ := hp.2
  exact ⟨ht, hw, he, contraction_on_canonical_row S hS k hT hreg ht hw⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_inverse_mass_contraction))
end MovingForcingConsumers
