/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.InverseMassCovariantRegularity
import RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace

/-! # Actual moving second derivatives and compact rough-Laplacian coefficients -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Actual moving Hessian and rough Laplacian retain joint smoothness, including tensor identity. -/
def movingVectorSecondOrderContract
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  ∀ U : ℝ → ∀ x : M, TangentSpace I x,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) →
    (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        (LeviCivita (g p.1)).hessian (LeviCivita (g p.1)) (U p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)))
      (D.regular ×ˢ (univ : Set M))) ∧
    (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        rawBundleConnLap (g p.1) (LeviCivita (g p.1)) (U p.1) p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M))) ∧
    ∀ t ∈ D.regular, ∀ x : M,
      vectorReconstructionAt x
        (rawTensorConnLap (g t) 1 0 (fun y => vectorEvaluationEquiv y (U t y)) x) =
      rawBundleConnLap (g t) (LeviCivita (g t)) (U t) x

/-- The actual positive compact connection output has joint regularity and proper-slab bounds. -/
def compactMovingVectorRoughContract
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  ∀ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (Γ p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) →
    ∃ L : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ t, compactTangentTensorEquiv (g t) (L t) =
        vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t))) ∧
      (∀ t x, (L t).val x = -vectorReconstructionAt x
        (rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x)) ∧
      (∀ t, tsupport ((L t).val : ∀ x, TangentSpace I x) ⊆
        tsupport ((Γ t).val : ∀ x, TangentSpace I x)) ∧
      (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, (L p.1).val p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M))) ∧
      ∀ (J : Set ℝ), IsCompact J → J ⊆ D.regular →
        ∀ (K : Set M), IsCompact K →
          (∀ t ∈ J, tsupport ((Γ t).val : ∀ x, TangentSpace I x) ⊆ K) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : M,
            (g t).inner x ((L t).val x) ((L t).val x) ≤ C

section
omit [SigmaCompactSpace M]

private lemma moving_hessian_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U : ℝ → ∀ x : M, TangentSpace I x)
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        (LeviCivita (g p.1)).hessian (LeviCivita (g p.1)) (U p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)))
      (D.regular ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hDU := moving_covariant_field_regularity g D hg U hU
  have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1,
        (LeviCivita (g p.2)).hessian (LeviCivita (g p.2)) (U p.2) p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := by
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := E →L[ℝ] E)
      (V₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    intro X
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := E) (V₂ := TangentSpace I)
    intro Y
    have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, X p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M)) :=
      (X.contMDiff.comp contMDiff_snd).contMDiffOn
    have hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, Y p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M)) :=
      (Y.contMDiff.comp contMDiff_snd).contMDiffOn
    have hV := hDU.clm_bundle_apply hY
    have hDV := moving_covariant_field_regularity g D hg
      (fun t x => (LeviCivita (g t)).toFun (U t) x (Y x)) hV
    have hDY := moving_covariant_field_regularity g D hg (fun _ => Y) hY
    have ht := (hDV.clm_bundle_apply hX).add_bundle
      ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle
        (hDU.clm_bundle_apply (hDY.clm_bundle_apply hX)))
    have ht' := ht.comp (contMDiffOn_snd.prodMk contMDiffOn_fst)
      (fun (p : M × ℝ) (h : p ∈ (univ : Set M) ×ˢ D.regular) => ⟨h.2, h.1⟩)
    apply ht'.congr
    intro p hp
    have hD := (hDU.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hp.2, hp.1⟩)).comp p.1
      (contMDiffAt_const.prodMk contMDiffAt_id)
    have hD' : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
        (fun x => (⟨x, (LeviCivita (g p.2)).toFun (U p.2) x⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
        p.1 := hD.mdifferentiableAt (by simp)
    congr 1
    rw [(LeviCivita (g p.2)).hessian_apply (LeviCivita (g p.2))
      hD' Y.mdifferentiableAt]
    simp only [neg_one_smul, sub_eq_add_neg]
  exact hs.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [I.Boundaryless] [T2Space M] in
private lemma metric_inner_invertible (g : SmoothRiemannianMetric I M) (x : M) :
    (g.inner x).IsInvertible := by
  let e := ((DifferentialGeometry.Geometry.Operator.metricFlatMap g x).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact ⟨e, by ext v w; rfl⟩

omit [I.Boundaryless] [T2Space M] in
private lemma metric_inverse_apply (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    g.inner x ((g.inner x).inverse a) v = a v := by
  obtain ⟨e, he⟩ := metric_inner_invertible g x
  rw [← he]
  simp

omit [I.Boundaryless] [T2Space M] in
private lemma metric_trace_inverse (g : SmoothRiemannianMetric I M) (x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    LinearMap.trace ℝ (TangentSpace I x) ((g.inner x).inverse.comp B).toLinearMap =
      ∑ i, B (b i) (b i) := by
  classical
  rw [linearMap_trace_eq_sum_inv_inner_apply g x b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ i, ∑ j, identityInvMetric i j *
    g.inner x ((g.inner x).inverse (B (b i))) (b j)) = _
  simp_rw [metric_inverse_apply]
  simp [identityInvMetric, diagonalInvMetric]

private def hessianPair (g q : SmoothRiemannianMetric I M)
    (U : ∀ x : M, TangentSpace I x) (x : M) (z : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace I x) ℝ
    (q.inner x z)).comp ((LeviCivita g).hessian (LeviCivita g) U x)

omit [I.Boundaryless] in
private lemma rough_pair_trace (g q : SmoothRiemannianMetric I M)
    (U : ∀ x : M, TangentSpace I x) (x : M) (z : TangentSpace I x)
    (hDU : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y => (⟨y, (LeviCivita g).toFun U y⟩ :
        TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) x) :
    q.inner x (rawBundleConnLap g (LeviCivita g) U x) z =
      LinearMap.trace ℝ (TangentSpace I x)
        ((g.inner x).inverse.comp (hessianPair g q U x z)).toLinearMap := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : @FiberBundle M E _ _ (TangentSpace I) _
      (fun x => (normedAddCommGroupTangentSpace I M x).toUniformSpace.toTopologicalSpace) :=
    TangentSpace.fiberBundle (I := I)
  let : @VectorBundle ℝ M E (TangentSpace I) _
      (fun x => (normedAddCommGroupTangentSpace I M x).toAddCommMonoid)
      (fun x => (normedSpaceTangentSpace I M x).toModule) _ _ _ _
      (fun x => (normedAddCommGroupTangentSpace I M x).toUniformSpace.toTopologicalSpace)
      inferInstance := TangentSpace.vectorBundle (I := I)
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metric_trace_inverse g x _ b hb]
  erw [rawBundleConnLap_eq_sum_hessian_of_orthonormal
      (I := I) (F := E) (V := TangentSpace I) g (LeviCivita g) hDU b hb]
  rw [q.symm]
  simp only [map_sum]
  rfl


private lemma hessian_pair_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U : ℝ → ∀ x : M, TangentSpace I x)
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)))
    (q : SmoothRiemannianMetric I M) (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, hessianPair (g p.2) q (U p.2) p.1 (Z p.1)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hH := (moving_hessian_smooth g D hg U hU).comp
    (contMDiffOn_snd.prodMk contMDiffOn_fst)
    (fun (p : M × ℝ) (h : p ∈ (univ : Set M) ×ˢ D.regular) => ⟨h.2, h.1⟩)
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := E →L[ℝ] ℝ)
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
  intro X
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := ℝ) (V₂ := Bundle.Trivial M ℝ)
  intro Y
  have hX : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (⟨p.1, X p.1⟩ : TangentBundle I M))
      ((univ : Set M) ×ˢ D.regular) :=
    (X.contMDiff.comp contMDiff_fst).contMDiffOn
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (⟨p.1, Y p.1⟩ : TangentBundle I M))
      ((univ : Set M) ×ˢ D.regular) :=
    (Y.contMDiff.comp contMDiff_fst).contMDiffOn
  have hV := (hH.clm_bundle_apply hX).clm_bundle_apply hY
  intro p hp
  have hn := (isOpen_univ.prod D.regular_isOpen).mem_nhds hp
  have hm := ((metricFamilySmoothOn_stationary q D).metricCLMSmoothAt
    (D.regular_isOpen.mem_nhds hp.2) (x := p.1)).comp p
    (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hZ : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (⟨p.1, Z p.1⟩ : TangentBundle I M)) p :=
    Z.contMDiff.contMDiffAt.comp p contMDiffAt_fst
  exact (ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    hm hZ (hV.contMDiffAt hn)).contMDiffWithinAt


private lemma moving_rough_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U : ℝ → ∀ x : M, TangentSpace I x)
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        rawBundleConnLap (g p.1) (LeviCivita (g p.1)) (U p.1) p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q := g 0
  let L := fun (p : M × ℝ) =>
    rawBundleConnLap (g p.2) (LeviCivita (g p.2)) (U p.2) p.1
  have hDU := moving_covariant_field_regularity g D hg U hU
  have hflat : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, q.inner p.1 (L p)⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)))
      ((univ : Set M) ×ˢ D.regular) := by
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := ℝ) (V₂ := Bundle.Trivial M ℝ)
    intro Z
    have hB := hessian_pair_smooth g D hg U hU q Z
    have htr : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => LinearMap.trace ℝ (TangentSpace I p.1)
          (((g p.2).inner p.1).inverse.comp
            (hessianPair (g p.2) q (U p.2) p.1 (Z p.1))).toLinearMap)
        ((univ : Set M) ×ˢ D.regular) := by
      intro p hp
      have hn := (isOpen_univ.prod D.regular_isOpen).mem_nhds hp
      have hm := (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.2) (x := p.1)).comp p
        (contMDiffAt_snd.prodMk contMDiffAt_fst)
      have hi := ContMDiffAt.clm_bundle_inverse (𝕜 := ℝ) (I := I)
        (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
        (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
        hm (metric_inner_invertible (g p.2) p.1)
      have ha := ContMDiffAt.clm_bundle_comp (𝕜 := ℝ) (I := I)
        (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ) (F₃ := E)
        (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
        (V₃ := TangentSpace I) (b := Prod.fst)
        (φ := fun p => hessianPair (g p.2) q (U p.2) p.1 (Z p.1))
        (ψ := fun p => ((g p.2).inner p.1).inverse) hi (hB.contMDiffAt hn)
      exact ha.trace_bundle.contMDiffWithinAt
    have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => q.inner p.1 (L p) (Z p.1))
        ((univ : Set M) ×ˢ D.regular) := by
      apply htr.congr
      intro p hp
      have hd := (hDU.contMDiffAt
        ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hp.2, hp.1⟩)).comp p.1
        (contMDiffAt_const.prodMk contMDiffAt_id)
      have hd' : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
          (fun x => (⟨x, (LeviCivita (g p.2)).toFun (U p.2) x⟩ :
            TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
          p.1 := hd.mdifferentiableAt (by simp)
      exact rough_pair_trace (g p.2) q (U p.2) p.1 (Z p.1) hd'
    intro p hp
    apply Bundle.contMDiffWithinAt_totalSpace.mpr
    exact ⟨contMDiffWithinAt_fst, hs p hp⟩
  have hL : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (⟨p.1, L p⟩ : TangentBundle I M))
      ((univ : Set M) ×ˢ D.regular) := by
    intro p hp
    have hn := (isOpen_univ.prod D.regular_isOpen).mem_nhds hp
    have hm := ((metricFamilySmoothOn_stationary q D).metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds hp.2) (x := p.1)).comp p
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
    have hi := ContMDiffAt.clm_bundle_inverse (𝕜 := ℝ) (I := I)
      (J := I.prod 𝓘(ℝ, ℝ)) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
      (V₁ := TangentSpace I) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      hm (metric_inner_invertible q p.1)
    have hs := (hi.clm_bundle_apply (hflat.contMDiffAt hn)).contMDiffWithinAt
      (s := (univ : Set M) ×ˢ D.regular)
    apply hs.congr
    · intro a _
      congr 1
      change L a = (q.inner a.1).inverse (q.inner a.1 (L a))
      obtain ⟨e, he⟩ := metric_inner_invertible q a.1
      rw [← he]
      simp
    · congr 1
      change L p = (q.inner p.1).inverse (q.inner p.1 (L p))
      obtain ⟨e, he⟩ := metric_inner_invertible q p.1
      rw [← he]
      simp
  exact hL.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)


private lemma vector_rough_reconstruction (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    vectorReconstructionAt x
      (rawTensorConnLap g 1 0 (fun y => vectorEvaluationEquiv y (U y)) x) =
      rawBundleConnLap g (LeviCivita g) U x := by
  classical
  have hcov := leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hDU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y => (⟨y, (LeviCivita g).toFun U y⟩ :
        TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) :=
    contMDiffOn_univ.mp (hcov.contMDiff.contMDiff
      (by simpa using U.contMDiff.contMDiffOn))
  simp only [rawTensorConnLap_def, rawBundleConnLap_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => (LeviCivita g).toFun U y (Y y), hDU.clm_bundle_apply Y.contMDiff⟩
  have he : covApply (TensorRSNabla.tensorRSCovariantDerivative I M 1 0 (LeviCivita g))
        (smoothOrthoFrame g x i) (fun y => vectorEvaluationEquiv y (U y)) =
      fun y => vectorEvaluationEquiv y (V y) := by
    funext y
    exact tensorRSCovariantDerivative_covectorEvaluationField g U y (Y y)
  rw [he, map_sub]
  erw [tensorRSCovariantDerivative_covectorEvaluationField g V,
    tensorRSCovariantDerivative_covectorEvaluationField g U]
  simp only [vectorReconstructionAt_interiorProduct]
  rfl

/-- The original smooth metric family gives actual second-order coefficient regularity. -/
theorem moving_vector_second_order
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : movingVectorSecondOrderContract g D := by
  intro U hU
  refine ⟨moving_hessian_smooth g D hg U hU, moving_rough_smooth g D hg U hU, ?_⟩
  intro t ht x
  have hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, U t y⟩ : TangentBundle I M)) := fun y =>
    (hU.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  exact vector_rough_reconstruction (g t) ⟨U t, hu⟩ x


open private roughField rough_value rough_support
  from RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator

/-- Construct the actual compact connection output, with joint regularity and proper-slab bounds. -/
theorem compact_moving_vector_rough
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : compactMovingVectorRoughContract g D := by
  intro Γ hΓ
  let L := fun t => roughField (g t) (Γ t)
  have hv (t : ℝ) (x : M) : (L t).val x =
      -rawBundleConnLap (g t) (LeviCivita (g t)) (Γ t).val x := by
    rw [rough_value]
    change -vectorReconstructionAt x
      (rawTensorConnLap (g t) 1 0 (fun y => vectorEvaluationEquiv y ((Γ t).val y)) x) = _
    rw [vector_rough_reconstruction]
  have hL : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (L p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := by
    have hs := (contMDiffOn_const (c := (-1 : ℝ))).smul_bundle
      (moving_rough_smooth g D hg (fun t => (Γ t).val) hΓ)
    apply hs.congr
    intro p _
    congr 1
    simpa only [neg_one_smul] using hv p.1 p.2
  refine ⟨L, ?_, fun t x => rough_value (g t) (Γ t) x,
    fun t => rough_support (g t) (Γ t), hL, ?_⟩
  · intro t
    exact (compactTangentTensorEquiv (g t)).apply_symm_apply _
  · intro J hJ hJD K hK hsupport
    have hn : ContinuousOn
        (fun p : ℝ × M => (g p.1).inner p.2 ((L p.1).val p.2) ((L p.1).val p.2))
        (D.regular ×ˢ (univ : Set M)) := by
      intro p hp
      have hLa := hL.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)
      have hm := hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1) (x := p.2)
      have ht := ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
        hm hLa hLa
      have he := continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous
      exact (he.continuousAt.comp ht.continuousAt).continuousWithinAt
    obtain ⟨B, hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn
      (hn.mono (prod_mono hJD (subset_univ _)))
    refine ⟨max 0 B, le_max_left _ _, fun t ht x => ?_⟩
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hB (t, x) ⟨ht, hx⟩).trans (le_max_right _ _))
    · have hz : (L t).val x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hsupport t ht (rough_support (g t) (Γ t) h)))
      simp [hz]


end

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
