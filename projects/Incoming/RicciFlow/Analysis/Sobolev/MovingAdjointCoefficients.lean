/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder
import DifferentialGeometry.Geometry.Curvature.ScalarTrace

/-! # Actual moving curvature and compact adjoint coefficients -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Actual Ricci, its raised endomorphism and scalar curvature are jointly smooth. -/
def movingRicciCoefficientContract
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, ricciTensor (g p.1) p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (D.regular ×ˢ (univ : Set M))) ∧
  (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, ricciSharp (g p.1) p.2⟩ :
      TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
    (D.regular ×ˢ (univ : Set M))) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (D.regular ×ˢ (univ : Set M))

/-- The complete actual compact adjoint generator has smooth coefficients and slab bounds. -/
def compactMovingVectorGeneratorContract
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  ∀ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (Γ p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) →
    ∃ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ t x, (G t).val x = -vectorReconstructionAt x
        (rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ t)).toSection y) x) +
        ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x) ∧
      (∀ t, tsupport ((G t).val : ∀ x, TangentSpace I x) ⊆
        tsupport ((Γ t).val : ∀ x, TangentSpace I x)) ∧
      (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).val p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M))) ∧
      (∀ (J : Set ℝ), IsCompact J → J ⊆ D.regular →
        ∀ (K : Set M), IsCompact K →
          (∀ t ∈ J, tsupport ((Γ t).val : ∀ x, TangentSpace I x) ⊆ K) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : M,
            (g t).inner x ((G t).val x) ((G t).val x) ≤ C) ∧
      ∀ (t KR KS : ℝ)
        (hR : ∀ (x : M) (v : TangentSpace I x),
          |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
        (hS : ∀ x : M, |metricScalarAt (g t) x| ≤ KS)
        (a : TensorH1Compl (g t) 1 0),
        vectorH1AdjointForm (g t) hR hS a
          (smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) (Γ t)⟩) =
          ⟪TensorH1ComplToTensorL2 (g t) 1 0 a,
            (compactTangentTensorEquiv (g t) (G t) : TensorL2 1 0 (g t))⟫_ℝ

section
omit [SigmaCompactSpace M]

private lemma moving_curvature_apply_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        riemannOp (LeviCivita (g p.1)) p.2 (X p.2) (Y p.2) (Z p.2)⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, X p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) :=
    (X.contMDiff.comp contMDiff_snd).contMDiffOn
  have hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) :=
    (Y.contMDiff.comp contMDiff_snd).contMDiffOn
  have hZ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Z p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) :=
    (Z.contMDiff.comp contMDiff_snd).contMDiffOn
  have hDZ := moving_covariant_field_regularity g D hg (fun _ => Z) hZ
  have hDYZ := moving_covariant_field_regularity g D hg
    (fun t x => (LeviCivita (g t)).toFun Z x (Y x)) (hDZ.clm_bundle_apply hY)
  have hDXZ := moving_covariant_field_regularity g D hg
    (fun t x => (LeviCivita (g t)).toFun Z x (X x)) (hDZ.clm_bundle_apply hX)
  let : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_cast)
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, VectorField.mlieBracket I X Y x⟩ : TangentBundle I M)) := by
    intro x
    let : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
      rw [ENat.coe_top_add_one]
      infer_instance
    exact (X.contMDiff x).mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
      (Y.contMDiff x) (by rw [minSmoothness_of_isRCLikeNormedField, ENat.coe_top_add_one])
  have hb : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, VectorField.mlieBracket I X Y p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) :=
    (hbr.comp contMDiff_snd).contMDiffOn
  have hr := ((hDYZ.clm_bundle_apply hX).add_bundle
    ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle (hDXZ.clm_bundle_apply hY))).add_bundle
      ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle (hDZ.clm_bundle_apply hb))
  apply hr.congr
  intro p _
  congr 1
  rw [riemannOp_apply_smooth (LeviCivita (g p.1)) X.contMDiff Y.contMDiff Z.contMDiff]
  simp only [riemannSec, neg_one_smul, sub_eq_add_neg]
  rfl

private lemma moving_ricci_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => (⟨p.1, ricciTensor (g p.2) p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := E →L[ℝ] ℝ)
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
  intro X
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := ℝ) (V₂ := Bundle.Trivial M ℝ)
  intro Y
  let R := fun (p : M × ℝ) =>
    ((riemannOp (LeviCivita (g p.2)) p.1).flip (X p.1)).flip (Y p.1)
  have hR : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, R p⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := by
    apply contMDiffOn_clm_section_of_apply
      (F₁ := E) (V₁ := TangentSpace I) (F₂ := E) (V₂ := TangentSpace I)
    intro Z
    exact (moving_curvature_apply_smooth g D hg Z X Y).comp
      (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)
  have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => ricciTensor (g p.2) p.1 (X p.1) (Y p.1))
      ((univ : Set M) ×ˢ D.regular) := by
    have htr : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ => LinearMap.trace ℝ (TangentSpace I p.1) (R p).toLinearMap)
        ((univ : Set M) ×ˢ D.regular) := by
      intro p hp
      exact (hR.contMDiffAt ((isOpen_univ.prod D.regular_isOpen).mem_nhds hp)).trace_bundle
        |>.contMDiffWithinAt
    apply htr.congr
    intro p _
    rw [ricciTensor_apply]
    congr 1
  intro p hp
  exact Bundle.contMDiffWithinAt_totalSpace.mpr ⟨contMDiffWithinAt_fst, hs p hp⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open private metric_inner_invertible
  from RicciFlow.Analysis.Sobolev.MovingVectorSecondOrder

private lemma ricci_sharp_inverse (g : SmoothRiemannianMetric I M) (x : M) :
    ricciSharp g x = (g.inner x).inverse.comp (ricciTensor g x) := by
  ext v
  have heq : g.inner x (ricciSharp g x v) = ricciTensor g x v := by
    ext w
    exact inner_ricciSharp g x v w
  change ricciSharp g x v = (g.inner x).inverse (ricciTensor g x v)
  rw [← heq]
  obtain ⟨e, he⟩ := metric_inner_invertible g x
  rw [← he]
  simp

private lemma moving_ricci_sharp_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, ricciSharp (g p.2) p.1⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR := moving_ricci_smooth g D hg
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
    (φ := fun p => ricciTensor (g p.2) p.1)
    (ψ := fun p => ((g p.2).inner p.1).inverse) hi (hR.contMDiffAt hn)
  simpa only [ricci_sharp_inverse] using ha.contMDiffWithinAt

private lemma moving_scalar_smooth
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => metricScalarAt (g p.2) p.1)
      ((univ : Set M) ×ˢ D.regular) := by
  have hA := moving_ricci_sharp_smooth g D hg
  intro p hp
  have ht := (hA.contMDiffAt ((isOpen_univ.prod D.regular_isOpen).mem_nhds hp)).trace_bundle
  simpa only [metricScalar_eq_trace_ricciSharp] using ht.contMDiffWithinAt

/-- Joint metric smoothness supplies the actual moving Ricci and scalar coefficients. -/
theorem moving_ricci_coefficients
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : movingRicciCoefficientContract g D := by
  have hswap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (p.2, p.1)) (D.regular ×ˢ (univ : Set M)) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  unfold movingRicciCoefficientContract
  refine ⟨?_, ?_, ?_⟩
  · exact (moving_ricci_smooth g D hg).comp
      hswap (fun _ h => ⟨h.2, h.1⟩)
  · exact (moving_ricci_sharp_smooth g D hg).comp
      hswap (fun _ h => ⟨h.2, h.1⟩)
  · have hs := (moving_scalar_smooth g D hg).comp hswap (fun _ h => ⟨h.2, h.1⟩)
    exact hs

end

open private generator generator_value generator_support generator_pairing
  from RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator

/-- Construct the complete actual compact adjoint generator and its moving coefficient bounds. -/
theorem compact_moving_vector_generator
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : compactMovingVectorGeneratorContract g D := by
  intro Γ hΓ
  obtain ⟨L, _, hLv, _, hL, _⟩ := compact_moving_vector_rough g D hg Γ hΓ
  obtain ⟨_, hR, hS⟩ := moving_ricci_coefficients g D hg
  let G := fun t => generator (g t) (Γ t)
  have hv (t : ℝ) (x : M) : (G t).val x = (L t).val x +
      ricciSharp (g t) x ((Γ t).val x) + metricScalarAt (g t) x • (Γ t).val x := by
    rw [generator_value, hLv]
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (G p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := by
    apply ((hL.add_bundle (hR.clm_bundle_apply hΓ)).add_bundle
      (hS.smul_bundle hΓ)).congr
    intro p _
    congr 1
    exact hv p.1 p.2
  refine ⟨G, fun t x => generator_value (g t) (Γ t) x,
    fun t => generator_support (g t) (Γ t), hG, ?_, ?_⟩
  · intro J hJ hJD K hK hsupport
    have hn : ContinuousOn
        (fun p : ℝ × M => (g p.1).inner p.2 ((G p.1).val p.2) ((G p.1).val p.2))
        (D.regular ×ˢ (univ : Set M)) := by
      intro p hp
      have hGa := hG.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)
      have hm := hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1) (x := p.2)
      have ht := ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
        hm hGa hGa
      have he := continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous
      exact (he.continuousAt.comp ht.continuousAt).continuousWithinAt
    obtain ⟨B, hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn
      (hn.mono (prod_mono hJD (subset_univ _)))
    refine ⟨max 0 B, le_max_left _ _, fun t ht x => ?_⟩
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hB (t, x) ⟨ht, hx⟩).trans (le_max_right _ _))
    · have hz : (G t).val x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hsupport t ht (generator_support (g t) (Γ t) h)))
      simp [hz]
  · intro t KR KS hRic hSc a
    exact generator_pairing (g t) hRic hSc (Γ t) a

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
