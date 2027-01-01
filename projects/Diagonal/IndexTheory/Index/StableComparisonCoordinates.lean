import IndexTheory.Index.LocalStableReferenceFamily
import IndexTheory.Index.PhaseStableComparison
import IndexTheory.Index.ContinuousStableOrientation
import IndexTheory.Index.OrientationFrameNaturality
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.StableComparisonCoordinates
open Set Topology Module
variable {B E F W : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : B → E →L[ℂ] F) (C : B → W →L[ℝ] F) (U : Submodule ℂ F)
  (R : B → F →L[ℝ] E × W) (S : B → F →L[ℂ] E × U)
  (hR : ∀ b, (((D b).restrictScalars ℝ).coprod (C b)).comp (R b) = ContinuousLinearMap.id ℝ F)
  (hS : ∀ b, (FiniteComplexStabilizer.complexAugmented U (D b)).comp (S b) = ContinuousLinearMap.id ℂ F)
  (b₀ : B)

/-- Restriction of a genuine complex continuous linear equivalence between
possibly different literal kernel carriers. -/
def realEquiv (e : E ≃L[ℂ] F) : E ≃L[ℝ] F where
  toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

/-- Common original real and genuine complex kernel chart domain. -/
def domain : Set B :=
  (fun b => ((D b).restrictScalars ℝ).coprod (C b)) ⁻¹'
    SplitKernelFamily.domain (((D b₀).restrictScalars ℝ).coprod (C b₀)) (R b₀) (hR b₀) ∩
  (fun b => FiniteComplexStabilizer.complexAugmented U (D b)) ⁻¹'
    ComplexKernelFrames.domain (FiniteComplexStabilizer.complexAugmented U (D b₀)) (S b₀) (hS b₀)

omit [TopologicalSpace B] in
theorem center_mem_domain : b₀ ∈ domain D C U R S hR hS b₀ :=
  ⟨SplitKernelFamily.center_mem_domain _ _ _,ComplexKernelFrames.center_mem_domain _ _ _⟩

theorem isOpen_domain [CompleteSpace E] [CompleteSpace W] [CompleteSpace U]
    (hD : Continuous D) (hC : Continuous C) : IsOpen (domain D C U R S hR hS b₀) := by
  have hd : Continuous (fun b => (D b).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp hD
  have ha : Continuous (fun b => ((D b).restrictScalars ℝ).coprod (C b)) := by
    have hh : (fun b => ((D b).restrictScalars ℝ).coprod (C b)) =
        fun b => ((D b).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E W) +
          (C b).comp (ContinuousLinearMap.snd ℝ E W) := by
      funext b
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hh]
    exact (hd.clm_comp continuous_const).add (hC.clm_comp continuous_const)
  have ht : Continuous (fun b => FiniteComplexStabilizer.complexAugmented U (D b)) := by
    have hh : (fun b => FiniteComplexStabilizer.complexAugmented U (D b)) =
        fun b => (D b).comp (ContinuousLinearMap.fst ℂ E U) +
          U.subtypeL.comp (ContinuousLinearMap.snd ℂ E U) := by
      funext b
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hh]
    exact (hD.clm_comp continuous_const).add continuous_const
  exact ((SplitKernelFamily.isOpen_domain _ _ _).preimage ha).inter
    ((ComplexKernelFrames.isOpen_domain _ _ _).preimage ht)

/-- The actual finite-model stable comparison in the two original kernel
frames. Its models are the literal center kernels, with inherited norms. -/
def equivalence (b : domain D C U R S hR hS b₀) :
    ((((D b₀).restrictScalars ℝ).coprod (C b₀)).ker × U) ≃L[ℝ]
      ((FiniteComplexStabilizer.complexAugmented U (D b₀)).ker × W) :=
  (((SplitKernelFamily.kernelEquiv _ _ (hR b₀) b.property.1).prodCongr
    (ContinuousLinearEquiv.refl ℝ U)).trans
      (StableKernelComparison.realComplexEquivalence (D b.val) (C b.val) U (R b.val) (S b.val)
        (hR b.val) (hS b.val))).trans
          ((realEquiv (ComplexKernelFrames.kernelEquiv _ _ (hS b₀) b.property.2).symm).prodCongr
            (ContinuousLinearEquiv.refl ℝ W))

omit [TopologicalSpace B] in
/-- The fixed-coordinate determinant cancellation is exactly the actual
fiber relative orientation, in the genuine real and complex kernel frames.
This identification precedes any local constancy or global gluing claim. -/
theorem relativeOrientation_coordinates
    {ι κ ν ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]
    (b : Basis ι ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U (D b₀)).ker)
    (w : Basis ω ℝ W) (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω))
    (x : domain D C U R S hR hS b₀)
    (o : Orientation ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker ι) :
    let k := SplitKernelFamily.kernelEquiv _ _ (hR b₀) x.property.1
    let f := ComplexKernelFrames.kernelEquiv _ _ (hS b₀) x.property.2
    RealComplexStableOrientation.relativeOrientation (D x.val) (C x.val) U (R x.val) (S x.val)
      (hR x.val) (hS x.val) (b.map k.toLinearEquiv) u (l.map f.toLinearEquiv) w j
      (Orientation.map ι k.toLinearEquiv o) =
    OrientationFactorCancellation.stableOrientationTransfer b
      (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
      (equivalence D C U R S hR hS b₀ x).toLinearEquiv j o := by
  let k := SplitKernelFamily.kernelEquiv _ _ (hR b₀) x.property.1
  let f := ComplexKernelFrames.kernelEquiv _ _ (hS b₀) x.property.2
  let e := (StableKernelComparison.realComplexEquivalence (D x.val) (C x.val) U
    (R x.val) (S x.val) (hR x.val) (hS x.val)).toLinearEquiv
  have hh : (k.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ U)).trans e =
      (equivalence D C U R S hR hS b₀ x).toLinearEquiv.trans
        ((realEquiv f).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ W)) := by
    apply LinearEquiv.ext
    intro v
    apply Prod.ext
    · exact (f.apply_symm_apply _).symm
    · rfl
  change OrientationFactorCancellation.stableOrientationTransfer (b.map k.toLinearEquiv)
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis (l.map f.toLinearEquiv))
    w e j (Orientation.map ι k.toLinearEquiv o) = _
  rw [ComplexReferenceOrientation.realBasis_map]
  exact OrientationFrameNaturality.transfer_coordinates b
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
    k.toLinearEquiv (realEquiv f).toLinearEquiv
    (equivalence D C U R S hR hS b₀ x).toLinearEquiv e j hh o

/-- Operator-norm continuity of the genuine finite-model comparison. The
full real W correction is retained in the proof's explicit coordinates. -/
theorem continuous_equivalence [CompleteSpace E] [CompleteSpace W]
    [FiniteDimensional ℂ U]
    [FiniteDimensional ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker]
    (hD : Continuous D) (hC : Continuous C) (hr : Continuous R) (hs : Continuous S) :
    Continuous (fun b : domain D C U R S hR hS b₀ =>
      (equivalence D C U R S hR hS b₀ b).toContinuousLinearMap) := by
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  have ha : Continuous (fun b => ((D b).restrictScalars ℝ).coprod (C b)) := by
    have hd : Continuous (fun b => (D b).restrictScalars ℝ) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).continuous.comp hD
    have hh : (fun b => ((D b).restrictScalars ℝ).coprod (C b)) =
        fun b => ((D b).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E W) +
          (C b).comp (ContinuousLinearMap.snd ℝ E W) := by
      funext b
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hh]
    exact (hd.clm_comp continuous_const).add (hC.clm_comp continuous_const)
  have hk : Continuous (fun b : domain D C U R S hR hS b₀ =>
      SplitKernelFamily.frame (((D b₀).restrictScalars ℝ).coprod (C b₀)) (R b₀) (hR b₀)
        (((D b.val).restrictScalars ℝ).coprod (C b.val))) :=
    (SplitKernelFamily.continuousOn_frame _ _ _).comp_continuous
      (ha.comp continuous_subtype_val) (fun b => b.property.1)
  apply continuous_clm_apply.mpr
  intro v
  let q := fun b : domain D C U R S hR hS b₀ =>
    SplitKernelFamily.frame (((D b₀).restrictScalars ℝ).coprod (C b₀)) (R b₀) (hR b₀)
      (((D b.val).restrictScalars ℝ).coprod (C b.val)) v.1 - R b.val v.2.val
  have hq : Continuous q := (hk.clm_apply continuous_const).sub
    ((hr.comp continuous_subtype_val).clm_apply continuous_const)
  have hcorr : Continuous (fun b : domain D C U R S hR hS b₀ => S b.val (C b.val (q b).2)) :=
    (hs.comp continuous_subtype_val).clm_apply ((hC.comp continuous_subtype_val).clm_apply hq.snd)
  change Continuous (fun b : domain D C U R S hR hS b₀ =>
    (ComplexKernelFrames.kernelProjection
      (FiniteComplexStabilizer.complexAugmented U (D b₀)) (S b₀) (hS b₀)
      ((q b).1+(S b.val (C b.val (q b).2)).1,v.2+(S b.val (C b.val (q b).2)).2),(q b).2))
  exact ((ComplexKernelFrames.kernelProjection _ _ _).continuous.comp
    ((hq.fst.add hcorr.fst).prodMk (continuous_const.add hcorr.snd))).prodMk hq.snd

/-- Local constancy in the actual original real and complex kernel frames,
with the exact finite index convention. This is local orientation coherence,
not an assumption of an already oriented Fredholm family. -/
theorem locally_constant [CompleteSpace E] [CompleteSpace W]
    [FiniteDimensional ℂ U]
    [FiniteDimensional ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker]
    (hD : Continuous D) (hC : Continuous C) (hr : Continuous R) (hs : Continuous S)
    {ι κ ν ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]
    (b : Basis ι ℝ (((D b₀).restrictScalars ℝ).coprod (C b₀)).ker)
    (u : Basis κ ℂ U)
    (l : Basis ν ℂ (FiniteComplexStabilizer.complexAugmented U (D b₀)).ker)
    (w : Basis ω ℝ W) (j : (ι ⊕ (κ × Fin 2)) ≃ ((ν × Fin 2) ⊕ ω)) :
    ∃ V : Set (domain D C U R S hR hS b₀), IsOpen V ∧
      (⟨b₀,center_mem_domain D C U R S hR hS b₀⟩ : domain D C U R S hR hS b₀) ∈ V ∧
      ∀ x ∈ V,
        OrientationFactorCancellation.stableOrientationTransfer b
          (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
          (equivalence D C U R S hR hS b₀ x).toLinearEquiv j =
        OrientationFactorCancellation.stableOrientationTransfer b
          (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
          (equivalence D C U R S hR hS b₀
            ⟨b₀,center_mem_domain D C U R S hR hS b₀⟩).toLinearEquiv j :=
  ContinuousStableOrientation.locally_constant b
    (ComplexReferenceOrientation.realBasis u) (ComplexReferenceOrientation.realBasis l) w
    (equivalence D C U R S hR hS b₀)
    (continuous_equivalence D C U R S hR hS b₀ hD hC hr hs) j
    ⟨b₀,center_mem_domain D C U R S hR hS b₀⟩

end IndexTheory.Index.StableComparisonCoordinates
#lint- only unusedArguments simpNF synTaut
