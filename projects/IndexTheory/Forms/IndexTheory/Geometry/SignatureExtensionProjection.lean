import IndexTheory.Geometry.SignatureTuplePullback
import IndexTheory.Geometry.SignatureDiracRestriction
import IndexTheory.Geometry.WhitneyFormRestriction
import IndexTheory.Geometry.CollarHalfBoundary
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Preserving chirality and harmonicity under ambient extension -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

include g in
omit [T2Space M] in
private theorem form_zero_on_closure {k : ℕ} (a : DifferentialForm (𝓡 4) M k)
    {A : Set M} (ha : ∀ x ∈ A, a x = 0) : ∀ x ∈ closure A, a x = 0 := by
  have hv : EqOn (fun x => metricExteriorInnerAt g x (a x) (a x)) (fun _ => 0) A := by
    intro x hx
    change metricExteriorInnerAt g x (a x) (a x) = 0
    rw [ha x hx]
    exact metricExteriorInnerAt_zero_left g x 0
  intro x hx
  have hh := hv.closure (contMDiff_metricExteriorInnerAt g a a).continuous continuous_const hx
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp hh

include g in
omit [T2Space M] in
/-- Smooth form tuples which vanish on a set also vanish on its closure. -/
private theorem tupleVanishesOn_closure {Φ : FormsM} {A : Set M}
    (hΦ : TupleVanishesOn Φ A) : TupleVanishesOn Φ (closure A) := by
  intro x hx
  exact ⟨form_zero_on_closure g Φ.1 (fun y hy => (hΦ y hy).1) x hx,
    form_zero_on_closure g Φ.2.1 (fun y hy => (hΦ y hy).2.1) x hx,
    form_zero_on_closure g Φ.2.2.1 (fun y hy => (hΦ y hy).2.2.1) x hx,
    form_zero_on_closure g Φ.2.2.2.1 (fun y hy => (hΦ y hy).2.2.2.1) x hx,
    form_zero_on_closure g Φ.2.2.2.2 (fun y hy => (hΦ y hy).2.2.2.2) x hx⟩

/-- A smooth extension of a negative harmonic tuple can be projected to negative chirality,
keeping its restriction and making its Dirac derivative vanish on the closed domain. -/
theorem exists_minusExtension_of_restriction {K : Set M}
    (hK : closure (_root_.interior K) = K)
    (Φ : let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
      DifferentialForm (𝓡 4) Ω 0 × DifferentialForm (𝓡 4) Ω 1 ×
      DifferentialForm (𝓡 4) Ω 2 × DifferentialForm (𝓡 4) Ω 3 × DifferentialForm (𝓡 4) Ω 4)
    (hminus : Φ ∈ (signatureComplex4
      (g.restrictOpen ⟨_root_.interior K,isOpen_interior⟩)
      (o.restrictOpen ⟨_root_.interior K,isOpen_interior⟩)).minus)
    (hD : (signatureComplex4
      (g.restrictOpen ⟨_root_.interior K,isOpen_interior⟩)
      (o.restrictOpen ⟨_root_.interior K,isOpen_interior⟩)).dirac Φ = 0)
    (γ : FormsM) (hγ : pullbackT
      (Subtype.val : (⟨_root_.interior K,isOpen_interior⟩ : Opens M) → M)
      contMDiff_subtype_val γ = Φ) :
    ∃ δ : FormsM, δ ∈ (signatureComplex4 g o).minus ∧
      pullbackT (Subtype.val : (⟨_root_.interior K,isOpen_interior⟩ : Opens M) → M)
        contMDiff_subtype_val δ = Φ ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac δ) K ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac δ)) K := by
  let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  let R := (DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4) (Subtype.val : Ω → M) contMDiff_subtype_val 0).prodMap
    ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4) (Subtype.val : Ω → M) contMDiff_subtype_val 1).prodMap
      ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4) (Subtype.val : Ω → M) contMDiff_subtype_val 2).prodMap
        ((DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4) (Subtype.val : Ω → M) contMDiff_subtype_val 3).prodMap
          (DifferentialForm.pullbackLinearMap (IM := 𝓡 4) (IN := 𝓡 4) (Subtype.val : Ω → M) contMDiff_subtype_val 4))))
  let C := signatureComplex4 g o
  let CΩ := signatureComplex4 (g.restrictOpen Ω) (o.restrictOpen Ω)
  have hloc := DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := 𝓡 4) Ω
  have hi (x : Ω) (v w : TangentSpace (𝓡 4) x) :
      g.inner (x : M) (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Ω → M) x v)
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Ω → M) x w) = (g.restrictOpen Ω).inner x v w := by
    rw [mfderiv_subtype_val,SmoothRiemannianMetric.restrictOpen_inner]
    rfl
  have ho (x : Ω) : Orientation.map (Fin 4)
      ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((o.restrictOpen Ω).orientation x) = o.orientation (x : M) := by
    have he : ((hloc x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
        LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) := by
      apply LinearEquiv.ext
      intro v
      change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Ω → M) x v = v
      rw [mfderiv_subtype_val]
      rfl
    rw [he]
    change Orientation.map (Fin 4) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
      (o.orientation (x : M)) = o.orientation (x : M)
    exact congrArg (fun e : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) ≃ _ =>
      e (o.orientation (x : M))) (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 4)) (Fin 4))
  have ht (a : FormsM) : CΩ.tau (R a) = R (C.tau a) :=
    tau_pullbackT (g.restrictOpen Ω) g (o.restrictOpen Ω) o
      (Subtype.val : Ω → M) hloc hi ho a
  let δ := (1/2 : ℝ) • (γ - C.tau γ)
  have hδ : δ ∈ C.minus := by
    rw [C.mem_minus]
    change C.tau ((1/2 : ℝ) • (γ - C.tau γ)) = -((1/2 : ℝ) • (γ - C.tau γ))
    rw [map_smul,map_sub,C.tau_tau,← smul_neg,neg_sub]
  have hγR : R γ = Φ := hγ
  have hR : R δ = Φ := by
    change R ((1/2 : ℝ) • (γ - C.tau γ)) = Φ
    rw [map_smul,map_sub,← ht,hγR,CΩ.mem_minus.mp hminus,sub_neg_eq_add,
      ← two_smul ℝ Φ,smul_smul]
    norm_num
  refine ⟨δ,hδ,hR,?_⟩
  have hDz : pullbackT (Subtype.val : Ω → M) contMDiff_subtype_val (C.dirac δ) = 0 := by
    rw [← dirac_restrictOpen g o Ω δ]
    exact (congrArg CΩ.dirac hR).trans hD
  have hint : TupleVanishesOn (C.dirac δ) (_root_.interior K) := by
    intro x hx
    have he := congrArg (fun a =>
      (a.1 (⟨x,hx⟩ : Ω),a.2.1 (⟨x,hx⟩ : Ω),a.2.2.1 (⟨x,hx⟩ : Ω),
        a.2.2.2.1 (⟨x,hx⟩ : Ω),a.2.2.2.2 (⟨x,hx⟩ : Ω))) hDz
    simp only [pullbackT,DeRham.pullback_subtype_val_apply,Prod.fst_zero,Prod.snd_zero,
      DifferentialForm.zero_apply] at he
    exact ⟨congrArg (fun z => z.1) he,congrArg (fun z => z.2.1) he,
      congrArg (fun z => z.2.2.1) he,congrArg (fun z => z.2.2.2.1) he,
      congrArg (fun z => z.2.2.2.2) he⟩
  have hD1 := tupleVanishesOn_closure g hint
  have hD2 := tupleVanishesOn_closure g (hint.dirac g o isOpen_interior)
  rw [hK] at hD1 hD2
  exact ⟨hD1,hD2⟩

end IndexTheory
end
