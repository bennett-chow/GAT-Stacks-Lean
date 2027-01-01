/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorTimeTesting
import RicciFlow.Analysis.Sobolev.NativeWeightedTimeActions
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Affine

/-! # Canonical vector mass against geometric spacetime tests -/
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


private lemma scalar_path_contract {T : ℝ} (z : timeH1 ℝ T) (a : ℝ)
    (P : Icc (0 : ℝ) T → ℝ) (R : ℝ → ℝ)
    (hi : z.initial = a) (hR : z.deriv =ᵐ[timeMeasure T] R)
    (hP : ∀ t : Icc (0 : ℝ) T, z.toFun t = P t) :
    ∃! w : timeH1 ℝ T,
      w.initial = a ∧ (w.deriv =ᵐ[timeMeasure T] R) ∧
      (∀ t : Icc (0 : ℝ) T, w.toFun t = P t) ∧
      (∀ a b : Icc (0 : ℝ) T,
        IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  refine ⟨z, ⟨hi, hR, hP, ?_⟩, ?_⟩
  · intro a b
    have he := ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)) le_rfl) hR
    refine ⟨(z.intervalIntegrable_deriv a.property b.property).congr_ae he, ?_⟩
    rw [← hP b, ← hP a, z.toFun_sub_toFun a.property b.property]
    exact intervalIntegral.integral_congr_ae_restrict he
  · intro w hw
    exact timeH1.ext (hw.1.trans hi.symm) (Lp.ext (hw.2.1.trans hR.symm))

private lemma geometric_test_path (g : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) {φ : ℝ × M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J) :
    let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
    ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
      ∃ ζ : timeH1 (TensorH1Compl g 1 0) T,
        ζ.initial = compactVectorToH1 g
          (compactTangentMul (fun x => φ (0, x)) (hs ⟨0, le_rfl, hT.le⟩) X) ∧
        (∀ t : Icc (0 : ℝ) T, ζ.toFun t = compactVectorToH1 g
          (compactTangentMul (fun x => φ (t, x)) (hs t) X)) ∧
        ζ.deriv =ᵐ[timeMeasure T] fun r => compactVectorToH1 g
          (compactTangentMul (fun x => θ (projIcc 0 T hT.le r, x))
            (hd (projIcc 0 T hT.le r)) X) := by
  intro θ
  obtain ⟨A, B, C, F, hA, hB, hC, hF, hs, hd, ha, hb, hc, hf, TW, _, hTW, _⟩ :=
    exists_native_weighted_time_actions g hJ hφ hK hsupp hT hTJ
  refine ⟨hs, hd, ?_⟩
  intro X
  let u := timeH1.mk (compactVectorToH1 g X)
    (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.const T 0)
  have hut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : u.toFun t = compactVectorToH1 g X := by
    simpa only [smul_zero, add_zero] using timeH1.toFun_mk_const (compactVectorToH1 g X) 0 ht
  have hud : u.deriv =ᵐ[timeMeasure T] fun _ => 0 :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_const 0
  refine ⟨TW u, ?_, ?_, ?_⟩
  · rw [(hTW u).1]
    exact vectorH1Mul_core g _ _ A B hA hB _ _ X
  · intro t
    rw [(hTW u).2.1 t t.property, hut t t.property]
    exact vectorH1Mul_core g _ _ A B hA hB _ _ X
  · filter_upwards [(hTW u).2.2, hud, ae_restrict_mem measurableSet_Icc]
      with r hwr hur hr
    rw [hwr, hut r hr, hur, map_zero, add_zero]
    exact vectorH1Mul_core g _ _ C F hC hF _ _ X


private lemma replace_unique_test_clause {α : Type*}
    (A B C F : α → Prop) (Q R : Prop) (hQR : Q → R)
    (h : ∃! p, A p ∧ B p ∧ C p ∧ F p ∧ Q) :
    ∃! p, A p ∧ B p ∧ C p ∧ F p ∧ R := by
  obtain ⟨p, hp, hu⟩ := h
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hQR hp.2.2.2.2⟩, ?_⟩
  intro p' hp'
  exact hu p' ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp.2.2.2.2⟩

private lemma geometric_pairing (g : SmoothRiemannianMetric I M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ B)
    {T : ℝ} (hT : 0 < T)
    (a : TensorH1Compl g 1 0 →L[ℝ] ℝ)
    (flux massR : ℝ → TensorH1Compl g 1 0 →L[ℝ] ℝ)
    (mass : Icc (0 : ℝ) T → TensorH1Compl g 1 0 →L[ℝ] ℝ)
    (hTime : ∀ ζ : timeH1 (TensorH1Compl g 1 0) T,
      let P := fun t : Icc (0 : ℝ) T =>
        mass t (vectorH1Mul g χ hχ A B hA hB ha hb (ζ.toFun t))
      let R := fun r : ℝ =>
        flux r (vectorH1Mul g χ hχ A B hA hB ha hb (ζ.toFun r)) +
        massR r (vectorH1Mul g χ hχ A B hA hB ha hb (ζ.deriv r))
      ∃! z : timeH1 ℝ T,
        z.initial = a (vectorH1Mul g χ hχ A B hA hB ha hb ζ.initial) ∧
        (z.deriv =ᵐ[timeMeasure T] R) ∧
        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
        (∀ a b : Icc (0 : ℝ) T,
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r))
    (J : Set ℝ) (hJ : IsOpen J) (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    (K : Set M) (hK : IsCompact K)
    (hsupp : ∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K)
    (hTJ : Icc (0 : ℝ) T ⊆ J) :
    let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
    ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
      let Xφ := fun t : Icc (0 : ℝ) T => compactTangentMul χ hχ
        (compactTangentMul (fun x => φ (t, x)) (hs t) X)
      let Xθ := fun t : Icc (0 : ℝ) T => compactTangentMul χ hχ
        (compactTangentMul (fun x => θ (t, x)) (hd t) X)
      let core := compactVectorToH1 g
      let pt := projIcc 0 T hT.le
      let P := fun t : Icc (0 : ℝ) T => mass t (core (Xφ t))
      let R := fun r : ℝ => flux r (core (Xφ (pt r))) + massR r (core (Xθ (pt r)))
      ∃! z : timeH1 ℝ T,
        z.initial = a (core (Xφ ⟨0, le_rfl, hT.le⟩)) ∧
        (z.deriv =ᵐ[timeMeasure T] R) ∧
        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
        (∀ a b : Icc (0 : ℝ) T,
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  intro θ
  obtain ⟨hs, hd, hpath⟩ := geometric_test_path g hJ hφ hK hsupp hT hTJ
  refine ⟨hs, hd, ?_⟩
  intro X Xφ Xθ core pt P R
  obtain ⟨ζ, hζi, hζt, hζd⟩ := hpath X
  obtain ⟨z, hz, _⟩ := hTime ζ
  have hzi := hz.1
  have hzd := hz.2.1
  have hzt := hz.2.2.1
  let L := vectorH1Mul g χ hχ A B hA hB ha hb
  have hLi : L ζ.initial = core (Xφ ⟨0, le_rfl, hT.le⟩) := by
    rw [hζi]
    exact vectorH1Mul_core g χ hχ A B hA hB ha hb _
  have hLt (t : Icc (0 : ℝ) T) : L (ζ.toFun t) = core (Xφ t) := by
    rw [hζt t]
    exact vectorH1Mul_core g χ hχ A B hA hB ha hb _
  have hLd : (fun r => L (ζ.deriv r)) =ᵐ[timeMeasure T]
      fun r => core (Xθ (pt r)) := by
    filter_upwards [hζd] with r hr
    rw [hr]
    exact vectorH1Mul_core g χ hχ A B hA hB ha hb _
  have hzR : z.deriv =ᵐ[timeMeasure T] R := by
    filter_upwards [hzd, hLd, ae_restrict_mem measurableSet_Icc] with r hzr hdr hr
    dsimp only [R]
    rw [hzr, hdr, hLt ⟨r, hr⟩]
    simp only [pt, projIcc_of_mem hT.le hr]
  have hzP (t : Icc (0 : ℝ) T) : z.toFun t = P t := by
    exact (hzt t).trans (congrArg (mass t) (hLt t))
  exact scalar_path_contract z _ P R (hzi.trans (congrArg a hLi)) hzR hzP



set_option maxHeartbeats 1200000 in
-- Elaborate the retained canonical witnesses after the recorded default timeout.
def nativeCanonicalVectorGeometricTestingContract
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
    ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      let χV := fun x : V.val => χ x
      let hχV := hχ.comp contMDiff_subtype_val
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
                ∀ (J : Set ℝ) (_hJ : IsOpen J) (φ : ℝ × V.val → ℝ)
                  (_hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ
                    (J ×ˢ (univ : Set V.val)))
                  (K : Set V.val) (_hK : IsCompact K)
                  (_hsupp : ∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K)
                  (_hTJ : Icc (0 : ℝ) T ⊆ J),
                  let θ := fun p : ℝ × V.val => deriv (fun r => φ (r, p.2)) p.1
                  ∃ hs : ∀ t : Icc (0 : ℝ) T,
                    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)),
                  ∃ hd : ∀ t : Icc (0 : ℝ) T,
                    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => θ (t, x)),
                  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
                    let Xφ := fun t : Icc (0 : ℝ) T => compactTangentMul χV hχV
                      (compactTangentMul (fun x => φ (t, x)) (hs t) X)
                    let Xθ := fun t : Icc (0 : ℝ) T => compactTangentMul χV hχV
                      (compactTangentMul (fun x => θ (t, x)) (hd t) X)
                    let core := compactVectorToH1 qV
                    let P := fun t : Icc (0 : ℝ) T =>
                      vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)
                        (j (core (Xφ t)))
                    let R := fun r : ℝ =>
                      vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                        (pr r) (Y r) (core (Xφ (pt r))) +
                      vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                        (j (core (Xθ (pt r))))
                    ∃! z : timeH1 ℝ T,
                      z.initial = ⟪u, j (core (Xφ ⟨0, le_rfl, hT.le⟩))⟫_ℝ ∧
                      (z.deriv =ᵐ[timeMeasure T] R) ∧
                      (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                      (∀ a b : Icc (0 : ℝ) T,
                        IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 4800000 in
-- Normalize the retained canonical witnesses after the recorded default timeout.
/-- Test the canonical density against actual smooth compact spacetime vector fields. -/
theorem native_canonical_vector_geometric_testing
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (htest : nativeCanonicalVectorTimeTestingContract S k hT ht hw) :
    nativeCanonicalVectorGeometricTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorGeometricTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp χV hχV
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
  obtain ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, hCut⟩ := hData
  refine ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, ?_⟩
  intro Lχ j
  obtain ⟨ψ, hψ, hcψ, hsψ, hnear, hBound⟩ := hCut
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ M₀
  obtain ⟨C, hC, hEach⟩ := hBound
  refine ⟨C, hC, ?_⟩
  intro Z u Y
  let a := (innerSL ℝ u).comp j
  let flux := fun r => vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
    F.ricciBound (pr r) (Y r)
  let mass := fun t : Icc (0 : ℝ) T =>
    (vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)).comp j
  let massR := fun r =>
    (vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))).comp j
  refine replace_unique_test_clause _ _ _ _ _ _ ?_ (hEach Z)
  intro hTest
  exact geometric_pairing (I := I) (M := V.val) qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
    hT a flux massR mass hTest

end DifferentialGeometry.PDE.RicciFlow
end
