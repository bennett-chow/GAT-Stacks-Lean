/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorWeakEquation
import RicciFlow.Analysis.Sobolev.VectorH1GradientContraction

/-! # Native scalar H1 trajectories for compact components of the canonical vector row -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Every compact differential component of the specified row has a unique bounded H1 lift. -/
def nativeCanonicalVectorScalarH1Contract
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
  ∀ V : O,
    let qV := q.restrictOpen V.val
    ∀ (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (_hcφ : HasCompactSupport φ),
      ∃ (B : ℝ) (hB : 0 ≤ B)
        (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV φ x) (gradFun qV φ x)) ≤ B),
        ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
          ∃! u : timeL2 (TensorH1Compl qV 0 0) T,
            ((fun r => scalarH1ToL2 qV (u r)) =ᵐ[timeMeasure T]
              fun r => vectorL2GradientContraction qV φ hφ B hB hb
                (hc.choose V Z (pt r))) ∧ ‖u‖ ^ 2 ≤ N

private lemma contraction_cutoff
    (q : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (ha : ∀ x, |χ x| ≤ A) (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (v : TensorL2 1 0 q) :
    vectorL2GradientContraction q φ hφ B hB hb (vectorL2Mul q χ hχ A hA ha v) =
      vectorL2GradientContraction q φ hφ B hB hb v := by
  refine (denseRange_compactTangentTensorL2 q).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2Mul_core, vectorL2GradientContraction_core,
    vectorL2GradientContraction_core]
  apply Lp.ext
  filter_upwards [(memLp_compactTangent_contraction q φ hφ
    (compactTangentMul χ hχ U)).coeFn_toLp,
    (memLp_compactTangent_contraction q φ hφ U).coeFn_toLp] with x hx hy
  rw [hx, hy]
  change q.inner x (gradFun q φ x) (χ x • U.val x) =
    q.inner x (gradFun q φ x) (U.val x)
  by_cases hs : x ∈ tsupport φ
  · rw [hone x hs, one_smul]
  · have hz : gradFun q φ x = 0 := by
      by_contra hne
      exact hs (support_gradFun_subset q φ hne)
    simp only [hz, map_zero]
    rfl

set_option maxHeartbeats 4800000 in
-- Retained default and 1200000 runs exhaust full native witness elaboration.
/-- Compact differential components of the actual canonical row have unique scalar H1 lifts. -/
theorem native_canonical_vector_scalar_h1 (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    nativeCanonicalVectorScalarH1Contract S k hT ht := by
  classical
  unfold nativeCanonicalVectorScalarH1Contract
  intro q O _σO Test hc pt V qV φ hφ hcφ
  obtain ⟨B, C, hB, hb, _hC, _hCb, L, hL, _hLuniq⟩ :=
    exists_vectorH1GradientContraction_of_compactSupport qV φ hφ hcφ
  let K : Set M := Subtype.val '' tsupport φ
  have hK : IsCompact K := hcφ.image continuous_subtype_val
  have hKV : K ⊆ (V.val : Set M) := by
    rintro x ⟨y, _hy, rfl⟩
    exact y.property
  obtain ⟨χ, hχ, hχc, hχs, _hχrange, hχnear⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := I) hK V.val.isOpen hKV
  have hone (x : V.val) (hx : x ∈ tsupport φ) : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hχnear) x ⟨x, hx, rfl⟩).self_of_nhds
  obtain ⟨_F, _b, _hb, hlocal⟩ := hw V
  obtain ⟨A, hA, ha, M₀, hM₀, hY⟩ := hlocal χ hχ hχc hχs
  refine ⟨B, hB, hb, ‖L‖ ^ 2 * M₀, mul_nonneg (sq_nonneg _) hM₀, ?_⟩
  intro Z
  obtain ⟨Y, hYs, _hYuniq⟩ := hY Z
  let u : timeL2 (TensorH1Compl qV 0 0) T := L.compLpL 2 (timeMeasure T) Y
  have hu : (fun r => scalarH1ToL2 qV (u r)) =ᵐ[timeMeasure T]
      fun r => vectorL2GradientContraction qV φ hφ B hB hb (hc.choose V Z (pt r)) := by
    filter_upwards [L.coeFn_compLpL Y, hYs.1] with r hur hyr
    calc
      scalarH1ToL2 qV (u r) = scalarH1ToL2 qV (L (Y r)) :=
        congrArg (scalarH1ToL2 qV) hur
      _ = vectorL2GradientContraction qV φ hφ B hB hb
          (TensorH1ComplToTensorL2 qV 1 0 (Y r)) :=
        congrArg (fun R : TensorH1Compl qV 1 0 →L[ℝ]
          Lp ℝ 2 (riemannianVolumeMeasure I V.val qV) => R (Y r)) hL.1
      _ = vectorL2GradientContraction qV φ hφ B hB hb
          (vectorL2Mul qV (fun x : V.val => χ x)
            (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x)
              (hc.choose V Z (pt r))) :=
        congrArg (vectorL2GradientContraction qV φ hφ B hB hb) hyr
      _ = vectorL2GradientContraction qV φ hφ B hB hb (hc.choose V Z (pt r)) :=
        contraction_cutoff qV φ (fun x : V.val => χ x) hφ
          (hχ.comp contMDiff_subtype_val) B A hB hA hb (fun x => ha x) hone _
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · calc
      ‖u‖ ^ 2 ≤ (‖L‖ * ‖Y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((L.compLpL 2 (timeMeasure T)).le_of_opNorm_le
          (ContinuousLinearMap.norm_compLpL_le L) Y) 2
      _ = ‖L‖ ^ 2 * ‖Y‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖L‖ ^ 2 * M₀ := mul_le_mul_of_nonneg_left hYs.2.1 (sq_nonneg _)
  · intro v hv
    apply Lp.ext
    filter_upwards [hv.1, hu] with r hvr hur
    exact scalarH1ToL2_injective qV (hvr.trans hur.symm)

end DifferentialGeometry.PDE.RicciFlow
end
