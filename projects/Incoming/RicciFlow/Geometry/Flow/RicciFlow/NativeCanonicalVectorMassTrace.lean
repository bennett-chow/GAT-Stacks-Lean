/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFluxTimeL2
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorWeakEquation

/-! # Temporal H1 traces of canonical compact-test moving mass -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
private lemma scalar_mass_path {T A : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (flux : ℝ → ℝ) (mass : Icc (0 : ℝ) T → ℝ) (f : timeL2 ℝ T)
    (hf : f =ᵐ[timeMeasure T] flux)
    (hm : ∀ t, mass t = a + ∫ r in (0 : ℝ)..t, flux r)
    (hn : ‖f‖ ≤ A) :
    ∃! p : timeH1 ℝ T,
      p.initial = a ∧ (p.deriv =ᵐ[timeMeasure T] flux) ∧
        (∀ t : Icc (0 : ℝ) T, p.toFun t = mass t) ∧ ‖p.deriv‖ ≤ A := by
  let p : timeH1 ℝ T := timeH1.mk a f
  refine ⟨p, ⟨rfl, hf, ?_, hn⟩, ?_⟩
  · intro t
    have heI := ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT⟩ t.property)) le_rfl) hf
    calc
      p.toFun t = a + ∫ r in (0 : ℝ)..t, f r := rfl
      _ = a + ∫ r in (0 : ℝ)..t, flux r :=
        congrArg (fun b => a + b) (intervalIntegral.integral_congr_ae_restrict heI)
      _ = mass t := (hm t).symm
  · intro p' hp'
    apply timeH1.ext hp'.1
    exact Lp.ext (hp'.2.1.trans hf.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 1200000 in
-- Elaborate the fixed nested weak-equation witnesses after the recorded default timeout.
/-- Temporal H1 regularity of the actual compact-test moving mass, with its original trace. -/
def nativeCanonicalVectorMassTraceContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) : Prop :=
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
    let F := (hw V).choose
    let b := (hw V).choose_spec.choose
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
        (hcomp : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V.val : Set M)),
        let Hχ := (hw V).choose_spec.choose_spec.2 χ hχ hcomp hsupp
        let M₀ := Hχ.choose_spec.choose_spec.choose_spec.choose
        ∀ Z : Test,
          let u := (exists_unique_native_source_open_extension q V.val
            Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
          let Y := (Hχ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
          ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) →
            let z := smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
            let jz := TensorH1ComplToTensorL2 qV 1 0 z
            ∃! p : timeH1 ℝ T,
              p.initial = ⟪u, jz⟫_ℝ ∧
              (p.deriv =ᵐ[timeMeasure T] fun r => vectorMetricFamilyFlux qV g
                F.metricBound F.connectionBound F.ricciBound (pr r) (Y r) z) ∧
              (∀ t : Icc (0 : ℝ) T, p.toFun t =
                vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) jz) ∧
              ‖p.deriv‖ ≤ C * ‖z‖ * Real.sqrt M₀

/-- The same canonical density has a temporal H1 mass path for every compact test. -/
theorem native_canonical_vector_mass_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    nativeCanonicalVectorMassTraceContract S k hT ht hw := by
  unfold nativeCanonicalVectorMassTraceContract
  intro q O _σO Test hc pt pr V qV g F b
  have hp : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hFlux := exists_vectorMetricFamilyFlux_time_L2 qV g
    F.metricBound F.connectionBound F.ricciBound
      (isSolutionOn_restrictOpen S hS V.val).smoothMetric hKD
      (zero_le_one.trans F.curvatureConstant_ge_one) T pr hp
  let L := hFlux.choose
  have hL : 1 ≤ L := hFlux.choose_spec.1
  refine ⟨L, hL, ?_⟩
  intro χ hχ hcomp hsupp Hχ M₀ Z u Y X hnear z jz
  have hY := (Hχ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose_spec.1
  have hYn : ‖Y‖ ^ 2 ≤ M₀ := hY.2.1
  have hEq (t : Icc (0 : ℝ) T) := hY.2.2 X hnear t
  let f := (hFlux.choose_spec.2 Y z).choose
  have hf := (hFlux.choose_spec.2 Y z).choose_spec.1
  exact scalar_mass_path hT.le ⟪u, jz⟫_ℝ
    (fun r => vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
      (pr r) (Y r) z)
    (fun t => vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) jz)
    f hf.1 (fun t => (hEq t).2)
    (hf.2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hYn)
      (mul_nonneg (zero_le_one.trans hL) (norm_nonneg z))))

end DifferentialGeometry.PDE.RicciFlow
end
