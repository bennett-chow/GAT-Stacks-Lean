import IndexTheory.Geometry.ProductNeckFormExtension
import IndexTheory.Geometry.SignatureTuplePullback
import IndexTheory.Hodge.CollarAPSExtension
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Ambient extension of actual APS-harmonic interior solutions -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  {ĝ : SmoothRiemannianMetric (𝓡 4) U} {oU : ManifoldOrientation (𝓡 4) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {E : CylindricalEnd U Y ĝ oU h oY}
  {gN : SmoothRiemannianMetric (𝓡 4) N} {oN : ManifoldOrientation (𝓡 4) N 4}
  (S : IsoElongation E gN oN)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (K : Set M)
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
variable (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))
  (hSc : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0, (F (S.c q) : M) = c q)

include hSc in
omit [T2Space M] [CompactSpace Y] in
private theorem collarPull_eq_ambientPullback {k : ℕ}
    (α : DifferentialForm (𝓡 4) (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) k) {q : Y × ℝ}
    (hq : q ∈ univ ×ˢ Ioo (-S.ε) 0) {δ : ℝ} (hδ : 0 < δ)
    (hχ : neckCut S.ε δ q = 1) :
    collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ)
      (DifferentialForm.pullback F F.contMDiff α) q =
      (DeRham.extendByZero (𝓡 4) α (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) := by
  let φ : N → M := fun x => F x
  have hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_subtype_val.comp F.contMDiff
  have he : (fun p => φ (S.c p)) =ᶠ[𝓝 q] (fun p => c p) :=
    Filter.eventually_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq) hSc
  have hd : (mfderiv (𝓡 4) (𝓡 4) F (S.c q)).comp
      (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) S.c q) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q := by
    have hh : (mfderiv (𝓡 4) (𝓡 4) φ (S.c q)).comp
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) S.c q) =
        mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q :=
      (mfderiv_comp q ((hφ (S.c q)).mdifferentiableAt (by simp))
        (S.c.mdifferentiableAt (by simp) (S.src hq))).symm.trans he.mfderiv_eq
    have hhF : mfderiv (𝓡 4) (𝓡 4) φ (S.c q) = mfderiv (𝓡 4) (𝓡 4) F (S.c q) :=
      DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
        (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) F (S.c q)
    rw [hhF] at hh
    exact hh
  have hα : α (F (S.c q)) = DeRham.extendByZero (𝓡 4) α (c q) := by
    have hh : DeRham.extendByZero (𝓡 4) α (F (S.c q) : M) = α (F (S.c q)) :=
      DeRham.extendByZero_of_mem (𝓡 4) α (F (S.c q)).property
    exact hh.symm.trans (congrArg (fun x : M => DeRham.extendByZero (𝓡 4) α x) (hSc q hq))
  rw [collarPull_apply_of_mem S.c _ _ _ (S.src hq),hχ,one_smul,
    DifferentialForm.pullback_apply,hα]
  apply ContinuousAlternatingMap.ext
  intro v
  change (DeRham.extendByZero (𝓡 4) α (c q)) (fun i =>
    mfderiv (𝓡 4) (𝓡 4) F (S.c q)
      (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) S.c q (v i))) = _
  apply congrArg (fun z : Fin k → EuclideanSpace ℝ (Fin 4) =>
    (DeRham.extendByZero (𝓡 4) α (c q)) z)
  funext i
  exact congrArg (fun L => L (v i)) hd

include hSc in
/-- A negative APS-harmonic solution on the interior extends to a smooth ambient tuple. The
restriction followed by the same interior diffeomorphism is exactly the given solution. -/
theorem IsoElongation.exists_ambientExtension_of_apsMinus
    (hK : IsCompact K)
    (hsrc : univ ×ˢ Ioo (-S.ε) S.ε ⊆ c.source)
    (hside : ∀ y t, t ∈ Ioo (-S.ε) S.ε → (c (y,t) ∈ K ↔ t ≤ 0))
    (hboundary : frontier K = range (fun y : Y => c (y,0)))
    (f : FormsN) (hf : f ∈ (signatureComplex4 gN oN).minus)
    (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    ∃ γ : FormsM, pullbackT F F.contMDiff
      (pullbackT (Subtype.val : (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) → M) contMDiff_subtype_val γ) = f := by
  let α := (pullbackTLinearEquiv F).symm f
  let w := S.apsNeckExtension hf hDf hAPS
  have hfa : pullbackT F F.contMDiff α = f := (pullbackTLinearEquiv F).apply_symm_apply f
  have hmatch (q : Y × ℝ) (hq : q ∈ univ ×ˢ Ioo (-(S.ε/4)) 0) :
      w.1 q = (DeRham.extendByZero (𝓡 4) α.1 (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) ∧
      w.2.1 q = (DeRham.extendByZero (𝓡 4) α.2.1 (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) ∧
      w.2.2.1 q = (DeRham.extendByZero (𝓡 4) α.2.2.1 (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) ∧
      w.2.2.2.1 q = (DeRham.extendByZero (𝓡 4) α.2.2.2.1 (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) ∧
      w.2.2.2.2 q = (DeRham.extendByZero (𝓡 4) α.2.2.2.2 (c q)).compContinuousLinearMap
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) := by
    have hq' : q ∈ univ ×ˢ Ioo (-S.ε) 0 :=
      ⟨mem_univ _,by linarith [S.ε_pos,hq.2.1],hq.2.2⟩
    have hδ : 0 < -q.2/2 := by linarith [hq.2.2]
    have hcut : neckCut S.ε (-q.2/2) q = 1 := by
      rw [neckCut_apply,neckCutProfile_eq_one S.ε_pos hδ
        (by linarith [S.ε_pos,hq.2.1]) (by linarith [hq.2.2])]
    have hh := S.apsNeckExtension_eq_collarPull hf hDf hAPS
      (by linarith [S.ε_pos,hq.2.1] : -(39*S.ε/64) < q.2) hδ
      (by linarith [hq.2.2] : q.2 ≤ -(-q.2/2)) q.1
    have hpull {k : ℕ} (a : DifferentialForm (𝓡 4) (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) k)
        (b : DifferentialForm (𝓡 4) N k) (hab : DifferentialForm.pullback F F.contMDiff a = b) :
        collarPull S.c (neckCut S.ε (-q.2/2)) (S.tsupport_cut_src hδ) b q =
        (DeRham.extendByZero (𝓡 4) a (c q)).compContinuousLinearMap
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q) := by
      rw [← hab]
      exact collarPull_eq_ambientPullback S c K F hSc a hq' hδ hcut
    exact ⟨hh.1.trans (hpull α.1 f.1 (congrArg (fun z : FormsN => z.1) hfa)),
      hh.2.1.trans (hpull α.2.1 f.2.1 (congrArg (fun z : FormsN => z.2.1) hfa)),
      hh.2.2.1.trans (hpull α.2.2.1 f.2.2.1 (congrArg (fun z : FormsN => z.2.2.1) hfa)),
      hh.2.2.2.1.trans (hpull α.2.2.2.1 f.2.2.2.1 (congrArg (fun z : FormsN => z.2.2.2.1) hfa)),
      hh.2.2.2.2.trans (hpull α.2.2.2.2 f.2.2.2.2 (congrArg (fun z : FormsN => z.2.2.2.2) hfa))⟩
  have hext {k : ℕ} (a : DifferentialForm (𝓡 4) (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) k)
      (b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ)) (Y × ℝ) k)
      (hb : ∀ q ∈ univ ×ˢ Ioo (-(S.ε/4)) 0,
        b q = (DeRham.extendByZero (𝓡 4) a (c q)).compContinuousLinearMap
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) c q)) :
      ∃ γ : DifferentialForm (𝓡 4) M k,
        DifferentialForm.pullback (Subtype.val : (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) → M) contMDiff_subtype_val γ = a := by
    obtain ⟨γ,_,hγ,_⟩ := exists_form_extending_productNeck c hK
      (by linarith [S.ε_pos] : 0 < S.ε/4)
      (fun q hq => hsrc ⟨mem_univ _,by constructor <;> linarith [S.ε_pos,hq.2.1,hq.2.2]⟩)
      (fun y t ht => hside y t (by constructor <;> linarith [S.ε_pos,ht.1,ht.2]))
      hboundary a b hb
    refine ⟨γ,ContMDiffSection.ext fun x => ?_⟩
    rw [DeRham.pullback_subtype_val_apply,hγ x x.property,
      DeRham.extendByZero_of_mem (𝓡 4) a x.property]
  obtain ⟨γ0,h0⟩ := hext α.1 w.1 (fun q hq => (hmatch q hq).1)
  obtain ⟨γ1,h1⟩ := hext α.2.1 w.2.1 (fun q hq => (hmatch q hq).2.1)
  obtain ⟨γ2,h2⟩ := hext α.2.2.1 w.2.2.1 (fun q hq => (hmatch q hq).2.2.1)
  obtain ⟨γ3,h3⟩ := hext α.2.2.2.1 w.2.2.2.1 (fun q hq => (hmatch q hq).2.2.2.1)
  obtain ⟨γ4,h4⟩ := hext α.2.2.2.2 w.2.2.2.2 (fun q hq => (hmatch q hq).2.2.2.2)
  refine ⟨(γ0,γ1,γ2,γ3,γ4),?_⟩
  have he : pullbackT (Subtype.val : (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) → M) contMDiff_subtype_val (γ0,γ1,γ2,γ3,γ4) = α :=
    Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  rw [he]
  exact hfa

end IndexTheory
end
