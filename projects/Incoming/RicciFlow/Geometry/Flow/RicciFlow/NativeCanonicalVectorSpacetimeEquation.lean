/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorTimeTesting
import RicciFlow.Analysis.Sobolev.VectorInverseMassSpacetimeTest
import RicciFlow.Analysis.Sobolev.VectorAdjointDiffusionPairing
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorReferenceTesting
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorAdjointTesting

/-! # Canonical vector spacetime diffusion equation -/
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


attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open private scalar_path_contract compact_mul_fixed from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorReferenceTesting
open private mass_rate_cutoff flux_rate_adjoint from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorAdjointTesting

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalar_field_support (φ : M → ℝ)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    tsupport (fun x => φ x • X.val x) ⊆ tsupport (X.val : ∀ x, TangentSpace I x) := by
  apply closure_mono
  intro x hx
  change φ x • X.val x ≠ 0 at hx
  intro hz
  apply hx
  rw [hz]
  change φ x • (0 : E) = 0
  exact smul_zero _

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private lemma cutoff_time_pairing (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hb : ∀ r ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ B)
    (u : TensorL2 1 0 q) (J : Icc (0 : ℝ) T → TensorL2 1 0 q)
    (flux : ℝ → TensorH1Compl q 1 0 →L[ℝ] ℝ)
    (hTime : ∀ ζ : timeH1 (TensorH1Compl q 1 0) T,
      let pt := projIcc 0 T hT.le
      let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
        sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
      let L := vectorH1Mul q χ hχ A B hA hB ha hbχ
      let j := TensorH1ComplToTensorL2 q 1 0
      let P := fun t : Icc (0 : ℝ) T =>
        vectorL2FamilyMass q g hb (pr t) (J t) (j (L (ζ.toFun t)))
      let R := fun r : ℝ => flux r (L (ζ.toFun r)) +
        vectorL2FamilyMass q g hb (pr r) (J (pt r)) (j (L (ζ.deriv r)))
      ∃! z : timeH1 ℝ T,
        z.initial = ⟪u, j (L ζ.initial)⟫_ℝ ∧ (z.deriv =ᵐ[timeMeasure T] R) ∧
        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
        (∀ a b : Icc (0 : ℝ) T,
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r))
    (U V : Icc (0 : ℝ) T → Core (I := I) (M := M))
    (hU : ∀ t, compactTangentMul χ hχ (U t) = U t)
    (hV : ∀ t, compactTangentMul χ hχ (V t) = V t)
    (ζ : timeH1 (TensorH1Compl q 1 0) T)
    (hi : ζ.initial = compactVectorToH1 q (U ⟨0, le_rfl, hT.le⟩))
    (ht : ∀ t : Icc (0 : ℝ) T, ζ.toFun t = compactVectorToH1 q (U t))
    (hd : ζ.deriv =ᵐ[timeMeasure T] fun r =>
      compactVectorToH1 q (V (projIcc 0 T hT.le r))) :
    let pt := projIcc 0 T hT.le
    let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
      sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
    ∃ z : timeH1 ℝ T,
      z.initial = ⟪u, compactVectorToL2 q (U ⟨0, le_rfl, hT.le⟩)⟫_ℝ ∧
      (z.deriv =ᵐ[timeMeasure T] fun r =>
        flux r (compactVectorToH1 q (U (pt r))) +
          vectorL2FamilyMass q g hb (pr r) (J (pt r)) (compactVectorToL2 q (V (pt r)))) ∧
      (∀ t : Icc (0 : ℝ) T, z.toFun t =
        vectorL2FamilyMass q g hb (pr t) (J t) (compactVectorToL2 q (U t))) := by
  intro pt pr
  let L := vectorH1Mul q χ hχ A B hA hB ha hbχ
  let j := TensorH1ComplToTensorL2 q 1 0
  have hLU (t : Icc (0 : ℝ) T) : L (compactVectorToH1 q (U t)) =
      compactVectorToH1 q (U t) :=
    (vectorH1Mul_core q χ hχ A B hA hB ha hbχ (U t)).trans
      (congrArg (compactVectorToH1 q) (hU t))
  have hLV (t : Icc (0 : ℝ) T) : L (compactVectorToH1 q (V t)) =
      compactVectorToH1 q (V t) :=
    (vectorH1Mul_core q χ hχ A B hA hB ha hbχ (V t)).trans
      (congrArg (compactVectorToH1 q) (hV t))
  obtain ⟨z, hz, _⟩ := hTime ζ
  refine ⟨z, ?_, ?_, ?_⟩
  · have h := hz.1
    change z.initial = ⟪u, j (L ζ.initial)⟫_ℝ at h
    simpa only [hi, hLU, j, TensorH1ComplToTensorL2_compactVectorToH1] using h
  · filter_upwards [hz.2.1, hd, ae_restrict_mem measurableSet_Icc] with r hr hdr hrT
    change z.deriv r = flux r (L (ζ.toFun r)) +
      vectorL2FamilyMass q g hb (pr r) (J (pt r)) (j (L (ζ.deriv r))) at hr
    rw [hr, hdr, ht ⟨r, hrT⟩, hLU, hLV]
    simp only [j, TensorH1ComplToTensorL2_compactVectorToH1,
      pt, projIcc_of_mem hT.le hrT]
  · intro t
    have h := hz.2.2.1 t
    change z.toFun t = vectorL2FamilyMass q g hb (pr t) (J t) (j (L (ζ.toFun t))) at h
    simpa only [ht, hLU, j, TensorH1ComplToTensorL2_compactVectorToH1] using h

private lemma spacetime_rate_adjoint (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B KR KS T : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hA : ∀ r ∈ K, VectorConnectionBound q (g r) B)
    (hR : ∀ r ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g r) x v v| ≤ KR * (g r).inner x v v)
    (hSc : ∀ r ∈ K, ∀ x : M, |metricScalarAt (g r) x| ≤ KS)
    (p : ℝ → K) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A : ℝ) (hA0 : 0 ≤ A) (ha : ∀ x, |ψ x| ≤ A)
    (J : ℝ → TensorL2 1 0 q) (Y : ℝ → TensorH1Compl q 1 0)
    (W Wdot : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hψW : ∀ r x, x ∈ tsupport ((W r).val : ∀ x, TangentSpace I x) → ψ x = 1)
    (hY : (fun r => TensorH1ComplToTensorL2 q 1 0 (Y r)) =ᵐ[timeMeasure T]
      fun r => vectorL2Mul q ψ hψ A hA0 ha (J r))
    (Q : ℝ → ℝ)
    (hm : ∀ r, vectorL2FamilyMass q g hb (p r) (J r) (compactVectorToL2 q (Wdot r)) =
      Q r - vectorL2FamilyMassRate q g hb hR hSc (p r) (J r) (compactVectorToL2 q (W r)))
    (z : timeH1 ℝ T)
    (hz : z.deriv =ᵐ[timeMeasure T] fun r =>
      vectorMetricFamilyFlux q g hb hA hR (p r) (Y r) (compactVectorToH1 q (W r)) +
        vectorL2FamilyMass q g hb (p r) (J r) (compactVectorToL2 q (Wdot r))) :
    z.deriv =ᵐ[timeMeasure T] fun r =>
      Q r - vectorMetricFamilyAdjoint q g hb hA hR hSc (p r) (Y r)
        (compactVectorToH1 q (W r)) := by
  filter_upwards [hz, hY] with r hzr hyr
  have hl : vectorL2FamilyMassRate q g hb hR hSc (p r)
      (TensorH1ComplToTensorL2 q 1 0 (Y r)) (compactVectorToL2 q (W r)) =
      vectorL2FamilyMassRate q g hb hR hSc (p r) (J r) (compactVectorToL2 q (W r)) := by
    rw [hyr]
    exact mass_rate_cutoff q g hb hR hSc (p r) ψ hψ A hA0 ha (W r) (hψW r) (J r)
  rw [hzr, hm, ← hl]
  have hf := flux_rate_adjoint q g hb hA hR hSc (p r) (Y r)
    (compactVectorToH1 q (W r))
  simp only [TensorH1ComplToTensorL2_compactVectorToH1] at hf
  linarith only [hf]

private lemma family_diffusion_pairing (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hA : ∀ r ∈ K, VectorConnectionBound q (g r) B)
    (hR : ∀ r ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g r) x v v| ≤ KR * (g r).inner x v v)
    (hSc : ∀ r ∈ K, ∀ x : M, |metricScalarAt (g r) x| ≤ KS)
    (t : K) (Γ A : Core (I := I) (M := M))
    (hG : ∀ x, A.val x = -TensorMetric.vectorReconstructionAt x
      (Geometry.Connection.rawTensorConnLap (g t) 1 0
        (fun y => (compactTangentTensorEquiv (g t) Γ).toSection y) x) +
      ricciSharp (g t) x (Γ.val x) + metricScalarAt (g t) x • Γ.val x)
    (φ : M → ℝ) (hs : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    let Ht := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
    let L := (compact_tensor_l2_contraction (g t) 1 0
      (compactTangentTensorEquiv (g t) Γ)).2.choose
    let Force := (compact_vector_first_order_forcing (g t) Γ A).choose_spec.2.choose
    ∃ hφL : MemLp φ 2 (riemannianVolumeMeasure I M (g t)),
    ∃ hΔL : MemLp (laplacian (Geometry.Connection.LeviCivita (g t)) (g t) φ) 2
      (riemannianVolumeMeasure I M (g t)),
      ∀ Y : TensorH1Compl q 1 0,
        -vectorMetricFamilyAdjoint q g hb hA hR hSc t Y
          (compactVectorToH1 q (compactTangentMul φ hs Γ)) =
        ⟪L (TensorH1ComplToTensorL2 (g t) 1 0 (Ht Y)),
          hΔL.toLp (laplacian (Geometry.Connection.LeviCivita (g t)) (g t) φ)⟫_ℝ +
          ⟪Force (Ht Y), hφL.toLp φ⟫_ℝ := by
  intro Ht L Force
  obtain ⟨hφL, hΔL, hp⟩ := vector_adjoint_diffusion_pairing (g t)
    (hR t t.property) (hSc t t.property) Γ A hG φ hs hc
  refine ⟨hφL, hΔL, ?_⟩
  intro Y
  have he : Ht (compactVectorToH1 q (compactTangentMul φ hs Γ)) =
      compactVectorToH1 (g t) (compactTangentMul φ hs Γ) :=
    vectorH1MetricEquiv_tangent q (g t) (hb t t.property) (hA t t.property) _
  change -vectorH1AdjointForm (g t) (hR t t.property) (hSc t t.property)
    (Ht Y) (Ht (compactVectorToH1 q (compactTangentMul φ hs Γ))) = _
  rw [he]
  exact hp (Ht Y)

set_option maxHeartbeats 1200000 in
-- Retained completed default exhaustion while normalizing canonical native witness types.
/-- The same canonical density satisfies the actual scalar diffusion spacetime identity. -/
def nativeCanonicalVectorSpacetimeEquationContract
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
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let F := (hw V).choose
    let b := (hw V).choose_spec.choose
    ∀ (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
        (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ (V.val : Set M)),
        (∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
        let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
        ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val))
          (_hχX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), χ x = 1),
          ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ r x, (Γ r).val x = Pro.MovingMass.vecCoefficient
              (g (c - r)) qV x (X.val x)) ∧
            (∀ r, tsupport ((Γ r).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            let A := fun t : Icc (0 : ℝ) T =>
              (vector_adjoint_compact_generator (g (c - t))
                (F.ricciBound (c - t)
                  ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                (F.scalarBound (c - t)
                  ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (Γ t)).choose
            ∀ (J : Set ℝ), IsOpen J → ∀ (φ : ℝ × V.val → ℝ),
              ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set V.val)) →
              ∀ K : Set V.val, IsCompact K →
                (∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K) → Icc (0 : ℝ) T ⊆ J →
                  let θ := fun p : ℝ × V.val => deriv (fun r => φ (r, p.2)) p.1
                  ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (t, x)),
                  ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => θ (t, x)),
                  ∃ hφL : ∀ t : Icc (0 : ℝ) T, MemLp (fun x => φ (t, x)) 2
                    (riemannianVolumeMeasure I V.val (g (c - t))),
                  ∃ hΔL : ∀ t : Icc (0 : ℝ) T,
                    MemLp (Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g (c - t)))
                      (g (c - t)) (fun x => φ (t, x))) 2
                      (riemannianVolumeMeasure I V.val (g (c - t))),
                    ∀ Z : Test,
                      let u := (exists_unique_native_source_open_extension q V.val
                        Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
                      let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
                      let Ht := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv qV (g (c - t))
                        (F.metricBound (c - t)
                          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                        (F.connectionBound (c - t)
                          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                      let L := fun t : Icc (0 : ℝ) T =>
                        (compact_tensor_l2_contraction (g (c - t)) 1 0
                          (compactTangentTensorEquiv (g (c - t)) (Γ t))).2.choose
                      let Force := fun t : Icc (0 : ℝ) T =>
                        (compact_vector_first_order_forcing (g (c - t))
                          (Γ t) (A t)).choose_spec.2.choose
                      let P := fun t : Icc (0 : ℝ) T =>
                        ⟪hc.choose V Z t, compactVectorToL2 qV
                          (compactTangentMul (fun x => φ (t, x)) (hs t) X)⟫_ℝ
                      let R := fun r : ℝ =>
                        ⟪hc.choose V Z (pt r), compactVectorToL2 qV
                          (compactTangentMul (fun x => θ (pt r, x)) (hd (pt r)) X)⟫_ℝ +
                        ⟪L (pt r) (TensorH1ComplToTensorL2 (g (c - pt r)) 1 0
                          (Ht (pt r) (Y r))),
                          (hΔL (pt r)).toLp (Geometry.Operator.laplacian
                            (Geometry.Connection.LeviCivita (g (c - pt r)))
                            (g (c - pt r)) (fun x => φ (pt r, x)))⟫_ℝ +
                        ⟪Force (pt r) (Ht (pt r) (Y r)),
                          (hφL (pt r)).toLp (fun x => φ (pt r, x))⟫_ℝ
                      (∃! z : timeH1 ℝ T,
                        z.initial = ⟪u, compactVectorToL2 qV
                          (compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X)⟫_ℝ ∧
                        (z.deriv =ᵐ[timeMeasure T] R) ∧
                        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                        (∀ a b : Icc (0 : ℝ) T,
                          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)) ∧
                      ((∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
                        ∫ r in (0 : ℝ)..T, R r = 0)


set_option maxHeartbeats 4800000 in
-- Retained default and local1200000 exhaustions normalizing canonical witness types.
/-- The canonical limiting density satisfies the actual spacetime diffusion identity. -/
theorem native_canonical_vector_spacetime_equation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (htest : nativeCanonicalVectorTimeTestingContract S k hT ht hw) :
    nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw := by
  unfold nativeCanonicalVectorSpacetimeEquationContract
  intro q O _σO Test hc pt V qV g F b χ hχ hcomp hsupp
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  let χV := fun x : V.val => χ x
  let hχV : ContMDiff I 𝓘(ℝ) ∞ χV := hχ.comp contMDiff_subtype_val
  have hData :
    ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
      ∃ haχ : ∀ x, |χV x| ≤ Aχ,
      ∃ hbχ : ∀ x, Real.sqrt (qV.inner x (gradFun qV χV x) (gradFun qV χV x)) ≤ Bχ,
        let Lχ := vectorH1Mul qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
        let j := TensorH1ComplToTensorL2 qV 1 0
        ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
          (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ (V.val : Set M)),
          (∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
          let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
          let M₀ := Hψ.choose_spec.choose_spec.choose_spec.choose
          ∃ C : ℝ, 1 ≤ C ∧ ∀ Z : Test,
            let u := (exists_unique_native_source_open_extension q V.val
              Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
            let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
            ∃! p : timeH1 (TensorH1Compl qV 1 0 →L[ℝ] ℝ) T,
              (∀ z, p.initial z = ⟪u, j (Lχ z)⟫_ℝ) ∧
              (p.deriv =ᵐ[timeMeasure T] fun r =>
                (vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                  (pr r) (Y r)).comp Lχ) ∧
              (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z =
                vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) (j (Lχ z))) ∧
              ‖p.deriv‖ ≤ C * Real.sqrt M₀ ∧
              ∀ ζ : timeH1 (TensorH1Compl qV 1 0) T,
                let P := fun t : Icc (0 : ℝ) T =>
                  vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)
                    (j (Lχ (ζ.toFun t)))
                let R := fun r : ℝ =>
                  vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                    (pr r) (Y r) (Lχ (ζ.toFun r)) +
                  vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                    (j (Lχ (ζ.deriv r)))
                ∃! z : timeH1 ℝ T,
                  z.initial = ⟪u, j (Lχ ζ.initial)⟫_ℝ ∧
                  (z.deriv =ᵐ[timeMeasure T] R) ∧
                  (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                  (∀ a b : Icc (0 : ℝ) T,
                    IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    htest V χ hχ hcomp hsupp
  let Aχ := hData.choose
  let Bχ := hData.choose_spec.choose
  have hAχ := hData.choose_spec.choose_spec.choose
  have hBχ := hData.choose_spec.choose_spec.choose_spec.choose
  have haχ := hData.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hbχ := hData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hCut := hData.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Lχ := vectorH1Mul qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
  let j := TensorH1ComplToTensorL2 qV 1 0
  let ψ := hCut.choose
  have hψ := hCut.choose_spec.choose
  have hcψ := hCut.choose_spec.choose_spec.choose
  have hsψ := hCut.choose_spec.choose_spec.choose_spec.choose
  have hnear := hCut.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hBound := hCut.choose_spec.choose_spec.choose_spec.choose_spec.2
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ X hχX
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith only [hr.1, hr.2])
    simpa only [sub_sub_cancel] using hh
  have hinv : vectorInverseMassSpacetimeTestContract (solutionOnRestrictOpen S V.val)
      qV hT F.metricBound F.ricciBound F.scalarBound :=
    exists_vectorInverseMass_spacetime_test (solutionOnRestrictOpen S V.val)
      (isSolutionOn_restrictOpen S hS V.val) qV hT hKD
      F.metricBound F.ricciBound F.scalarBound
  have hInv := hinv X
  let Γ := hInv.choose
  let Γdot := hInv.choose_spec.choose
  have hΓ := hInv.choose_spec.choose_spec.1
  have hΓs := hInv.choose_spec.choose_spec.2.1
  have hΓdot := hInv.choose_spec.choose_spec.2.2.1
  have hTests := hInv.choose_spec.choose_spec.2.2.2
  refine ⟨Γ, hΓ, hΓs, ?_⟩
  intro A J hJ φ hφ K hK hKφ hTJ θ
  have hScalar := hTests J hJ φ hφ K hK hKφ hTJ
  let hs := hScalar.choose
  let hd := hScalar.choose_spec.choose
  have hTest := hScalar.choose_spec.choose_spec
  have hDiff := fun t : Icc (0 : ℝ) T =>
    family_diffusion_pairing qV g F.metricBound F.connectionBound
      F.ricciBound F.scalarBound
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ (Γ t) (A t)
      (vector_adjoint_compact_generator (g (c - t))
        (F.ricciBound (c - t)
          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
        (F.scalarBound (c - t)
          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (Γ t)).choose_spec.1.1
      (fun x => φ (t, x)) (hs t) (hK.of_isClosed_subset (isClosed_tsupport _) (hKφ t (hTJ t.2)))
  let hφL := fun t : Icc (0 : ℝ) T => (hDiff t).choose
  let hΔL := fun t : Icc (0 : ℝ) T => (hDiff t).choose_spec.choose
  have hDiffPair := fun t : Icc (0 : ℝ) T => (hDiff t).choose_spec.choose_spec
  refine ⟨hs, hd, hφL, hΔL, ?_⟩
  intro Z u Y Ht L Force P R
  let U := fun t : Icc (0 : ℝ) T =>
    compactTangentMul (fun x => φ (t, x)) (hs t) (Γ t)
  let Vφ := fun t : Icc (0 : ℝ) T =>
    compactTangentMul (fun x => θ (t, x)) (hd t) (Γ t) +
      compactTangentMul (fun x => φ (t, x)) (hs t) (Γdot t)
  have hζ := hTest.1
  have hMass := hTest.2
  let ζ := hζ.choose
  have hζi := hζ.choose_spec.1.1
  have hζt := hζ.choose_spec.1.2.1
  have hζd := hζ.choose_spec.1.2.2
  have hzero (r : ℝ) (x : V.val)
      (hx : x ∉ tsupport (X.val : ∀ x, TangentSpace I x)) : (Γ r).val x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hΓs r).subset h))
  have hzeroD (t : Icc (0 : ℝ) T) (x : V.val)
      (hx : x ∉ tsupport (X.val : ∀ x, TangentSpace I x)) : (Γdot t).val x = 0 := by
    rw [hΓdot t x, funext (fun r => hzero r x hx)]
    exact deriv_const _ _
  have hfix (t : Icc (0 : ℝ) T) : compactTangentMul χV hχV (U t) = U t := by
    apply compact_mul_fixed χV hχV (U t) hχX
    intro x hx
    change φ (t, x) • (Γ t).val x = 0
    rw [hzero t x hx, smul_zero]
  have hfixD (t : Icc (0 : ℝ) T) : compactTangentMul χV hχV (Vφ t) = Vφ t := by
    apply compact_mul_fixed χV hχV (Vφ t) hχX
    intro x hx
    change θ (t, x) • (Γ t).val x + φ (t, x) • (Γdot t).val x = 0
    rw [hzero t x hx, hzeroD t x hx, smul_zero, smul_zero, add_zero]
  have hEach := hBound.choose_spec.2
  have hp := (hEach Z).choose_spec.1
  let flux := fun r => vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
    F.ricciBound (pr r) (Y r)
  have hPath := cutoff_time_pairing qV g hT F.metricBound χV hχV
    Aχ Bχ hAχ hBχ haχ hbχ u (fun t => hc.choose V Z t) flux hp.2.2.2.2
    U Vφ hfix hfixD ζ hζi hζt hζd
  let z := hPath.choose
  have hzi := hPath.choose_spec.1
  have hzR := hPath.choose_spec.2.1
  have hzP := hPath.choose_spec.2.2
  have hΓ0 : Γ 0 = X := by
    ext x
    rw [hΓ 0 x, sub_zero]
    exact Pro.MovingMass.vecCoefficient_self qV x (X.val x)
  have hzInitial : z.initial = ⟪u, compactVectorToL2 qV
      (compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X)⟫_ℝ := by
    have hU0 : U ⟨0, le_rfl, hT.le⟩ =
        compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X :=
      congrArg (compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩)) hΓ0
    exact hzi.trans (congrArg (fun W => ⟪u, compactVectorToL2 qV W⟫_ℝ) hU0)
  have hzPair (t : Icc (0 : ℝ) T) : z.toFun t = P t := by
    have hm : vectorL2FamilyMass qV g F.metricBound
        ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
        (hc.choose V Z t) (compactVectorToL2 qV (U t)) = P t :=
      (hMass t (hc.choose V Z t)).1
    have hm' : vectorL2FamilyMass qV g F.metricBound (pr t)
        (hc.choose V Z t) (compactVectorToL2 qV (U t)) = P t := by
      simpa only [pr, pt, projIcc_of_mem hT.le t.property] using hm
    exact (hzP t).trans hm'
  let ψV := fun x : V.val => ψ x
  let hψV : ContMDiff I 𝓘(ℝ) ∞ ψV := hψ.comp contMDiff_subtype_val
  let Aψ := Hψ.choose
  let hAψ := Hψ.choose_spec.choose
  let haψ := Hψ.choose_spec.choose_spec.choose
  have hY : (fun r => j (Y r)) =ᵐ[timeMeasure T] fun r =>
      vectorL2Mul qV ψV hψV Aψ hAψ (fun x => haψ x) (hc.choose V Z (pt r)) :=
    (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose_spec.1.1
  have hψU (t : Icc (0 : ℝ) T) (x : V.val)
      (hx : x ∈ tsupport ((U t).val : ∀ x, TangentSpace I x)) : ψV x = 1 := by
    have hsub : tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆
        tsupport ((Γ t).val : ∀ x, TangentSpace I x) :=
      scalar_field_support (fun y => φ (t, y)) (Γ t)
    have hxX := (hΓs t).subset (hsub hx)
    have hχx : χ (x : M) ≠ 0 := by rw [hχX x hxX]; exact one_ne_zero
    exact (hnear x (subset_tsupport χ hχx)).self_of_nhds
  let Q := fun r : ℝ => ⟪hc.choose V Z (pt r), compactVectorToL2 qV
    (compactTangentMul (fun x => θ (pt r, x)) (hd (pt r)) X)⟫_ℝ
  have hzAdj := spacetime_rate_adjoint qV g F.metricBound F.connectionBound
    F.ricciBound F.scalarBound pr ψV hψV Aψ hAψ (fun x => haψ x)
    (fun r => hc.choose V Z (pt r)) Y (fun r => U (pt r)) (fun r => Vφ (pt r))
    (fun r => hψU (pt r)) hY Q
    (fun r => (hMass (pt r) (hc.choose V Z (pt r))).2) z hzR
  have hzResidual : z.deriv =ᵐ[timeMeasure T] R := by
    filter_upwards [hzAdj] with r hr
    have hdif := hDiffPair (pt r) (Y r)
    change z.deriv r = Q r - vectorMetricFamilyAdjoint qV g F.metricBound
      F.connectionBound F.ricciBound F.scalarBound (pr r) (Y r)
        (compactVectorToH1 qV (U (pt r))) at hr
    change z.deriv r = Q r +
      ⟪L (pt r) (TensorH1ComplToTensorL2 (g (c - pt r)) 1 0 (Ht (pt r) (Y r))),
        (hΔL (pt r)).toLp _⟫_ℝ +
      ⟪Force (pt r) (Ht (pt r) (Y r)), (hφL (pt r)).toLp _⟫_ℝ
    rw [hr, sub_eq_add_neg, hdif, ← add_assoc]
  have hpath := scalar_path_contract z _ P R hzInitial hzResidual hzPair
  refine ⟨hpath, ?_⟩
  intro h0 hTφ
  have hzero0 : compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X = 0 := by
    ext x
    change φ (0, x) • X.val x = 0
    rw [h0 x, zero_smul]
  have hzeroT : compactTangentMul (fun x => φ (T, x)) (hs ⟨T, hT.le, le_rfl⟩) X = 0 := by
    ext x
    change φ (T, x) • X.val x = 0
    rw [hTφ x, zero_smul]
  have hend := hpath.choose_spec.1.2.2.2 ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩
  have hP0 : P ⟨0, le_rfl, hT.le⟩ = 0 := by
    change ⟪hc.choose V Z ⟨0, le_rfl, hT.le⟩,
      compactVectorToL2 qV
        (compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X)⟫_ℝ = 0
    rw [hzero0, map_zero]
    exact inner_zero_right _
  have hPT : P ⟨T, hT.le, le_rfl⟩ = 0 := by
    change ⟪hc.choose V Z ⟨T, hT.le, le_rfl⟩,
      compactVectorToL2 qV
        (compactTangentMul (fun x => φ (T, x)) (hs ⟨T, hT.le, le_rfl⟩) X)⟫_ℝ = 0
    rw [hzeroT, map_zero]
    exact inner_zero_right _
  exact hend.2.symm.trans ((congrArg₂ (fun a b : ℝ => a - b) hPT hP0).trans (sub_self 0))

end DifferentialGeometry.PDE.RicciFlow
end
