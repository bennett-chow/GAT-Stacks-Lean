import IndexTheory.Index.SpinCBundleDiracSmooth4

/-!
# Levi–Civita coefficients for the actual spin-c bundle

The tangent connection is the actual Levi–Civita connection of the supplied
smooth metric. Its Cartan overlap law is derived from the genuine coframe
transitions. Local smoothness uses the actual connector and locally smooth
frame sections, adapting the orthonormal expansion proof in pinned
`DifferentialGeometry.Geometry.Connection.OrthonormalFrame`.

The determinant connection remains separate supplied geometric data, with
its imaginary-value and character-overlap laws. No global determinant square
root, output regularity, or operator-covariance hypothesis is supplied.
Absolute orientation calibration and compatible cocycle existence remain
separate geometric producers.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

section LocalSmoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I] [IsContMDiffRiemannianBundle I ∞ F B]

/-- The actual Cartan coefficient applied to a locally smooth tangent field
is smooth locally. No globally smooth extension of the frame is required. -/
theorem contMDiffAt_cartanFrameConnection_vector
    (cov : CovariantDerivative I F B) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (q : ∀ y, B y ≃ₗᵢ[ℝ] F) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace F B)) U)
    {X : ∀ y, TangentSpace I y} {x : M} (hx : x ∈ U)
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y => cartanFrameConnection cov q y (X y)) x := by
  apply contMDiffAt_clm_of_pointwise
  intro u
  have hu := (hq u).contMDiffAt (hU.mem_nhds hx)
  have hD : ContMDiffAt I (I.prod 𝓘(ℝ, F)).tangent ∞ (fun y =>
      (⟨(⟨y, (q y).symm u⟩ : TotalSpace F B),
        mfderiv I (I.prod 𝓘(ℝ, F))
          (fun z => (⟨z, (q z).symm u⟩ : TotalSpace F B)) y (X y)⟩ :
          TangentBundle (I.prod 𝓘(ℝ, F)) (TotalSpace F B))) x :=
    ContMDiffAt.clm_apply_of_inCoordinates
      (IB₁ := I) (IB₂ := I.prod 𝓘(ℝ, F)) (IM := I)
      (F₁ := E) (E₁ := (TangentSpace I : M → Type _))
      (F₂ := E × F) (E₂ := (TangentSpace (I.prod 𝓘(ℝ, F)) : TotalSpace F B → Type _))
      (b₁ := fun y : M => y) (b₂ := fun y => (⟨y, (q y).symm u⟩ : TotalSpace F B))
      (ϕ := fun y => mfderiv I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, (q z).symm u⟩ : TotalSpace F B)) y)
      (v := X) (hu.mfderiv_const (m := ∞) (by simp)) hX hu
  have hK : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun y =>
      (⟨y, cov.connector (⟨y, (q y).symm u⟩ : TotalSpace F B)
        (mfderiv I (I.prod 𝓘(ℝ, F))
          (fun z => (⟨z, (q z).symm u⟩ : TotalSpace F B)) y (X y))⟩ : TotalSpace F B)) x :=
    (cov.contMDiff_connector hcov).contMDiffAt.comp x hD
  let a := stdOrthonormalBasis ℝ F
  have hs : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => ∑ k,
      inner ℝ ((q y).symm (a k))
        (cov.connector (⟨y, (q y).symm u⟩ : TotalSpace F B)
          (mfderiv I (I.prod 𝓘(ℝ, F))
            (fun z => (⟨z, (q z).symm u⟩ : TotalSpace F B)) y (X y))) • a k) x := by
    apply ContMDiffAt.sum
    intro k _
    exact (((hq (a k)).contMDiffAt (hU.mem_nhds hx)).inner_bundle hK).smul contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  simp only [cartanFrameConnection, neg_apply]
  rw [cov.coframeConnectionForm_apply q
    (fun v => ((hq v).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)), neg_neg]
  rw [← a.sum_repr (q y _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [a.repr_apply_apply]
  congr 1
  simpa only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe] using
    (q y).inner_map_map ((q y).symm (a k)) _

end LocalSmoothness

section Metric
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)

/-- The actual Levi–Civita tangent coefficient, in the shared column `d+T`
convention and using the chosen metric on the original tangent fibers. -/
def leviCivitaCartanForm (x : M) : TangentSpace I x →L[ℝ]
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrameConnection (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x

/-- Evaluation is the actual Levi–Civita derivative of the frame vector. -/
theorem leviCivitaCartanForm_apply {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) (u : EuclideanSpace ℝ (Fin 4)) :
    leviCivitaCartanForm g q x X u = (q x).toContinuousLinearEquiv g
      (LeviCivita g (fun y => ((q y).toContinuousLinearEquiv g).symm u) x X) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrameConnection_apply (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x hq X u

/-- In actual metric coframe coordinates, Levi–Civita is `d+T`. -/
theorem leviCivitaCartanForm_covariantDerivative {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    {s : ∀ y, TangentSpace I y}
    (hs : MDifferentiableAt I I.tangent (fun y => (⟨y, s y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    (q x).toContinuousLinearEquiv g (LeviCivita g s x X) =
      mvfderiv I (fun y => (q y).toContinuousLinearEquiv g (s y)) x X +
        leviCivitaCartanForm g q x X ((q x).toContinuousLinearEquiv g (s x)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrame_covariantDerivative (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x hq s hs X

/-- The chosen metric gives actual skew-adjoint Levi–Civita coefficients. -/
theorem leviCivitaCartanForm_skew [T2Space M] [BoundarylessManifold I M] {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    leviCivitaCartanForm g q x X ∈ skewAdjoint.submodule ℝ _ := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @cartanFrameConnection_mem_skewAdjoint (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (metricTangent_LeviCivita_isMetricCompatible g) q x hq X

/-- Local smooth frame sections produce smooth actual Levi–Civita components. -/
theorem contMDiffAt_leviCivitaCartanForm_vector [T2Space M] [BoundarylessManifold I M]
    {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {X : ∀ y, TangentSpace I y} {x : M} (hx : x ∈ U)
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (fun y => leviCivitaCartanForm g q y (X y)) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @contMDiffAt_cartanFrameConnection_vector (EuclideanSpace ℝ (Fin 4)) _ _ _ H _ I M _ _ _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g) (LeviCivita_isContMDiff g)
    q U hU hq X x hx hX

end Metric

section Cocycle
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The actual Levi–Civita coefficients satisfy the Cartan overlap law for
the genuine tangent representation. The law is derived from differentiation
of the coframe equality, not supplied as an operator-covariance hypothesis. -/
theorem leviCivitaCartanForm_overlap
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    leviCivitaCartanForm g (q j) x X =
      spinCTangentConjugate (C.transition i j x) (leviCivitaCartanForm g (q i) x X) -
        (mvfderiv I (fun y => spinCTangentCLM (C.transition i j y)) x X).comp
          (spinCTangentCLM ((C.transition i j x)⁻¹)) := by
  let R : M → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun y => spinCTangentCLM (C.transition i j y)
  have hnhds := ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx
  have hR : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      R x := ((C.contMDiffOn_tangentAction i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hm (y : M) (hy : y ∈ C.baseSet i ∩ C.baseSet j) (v : TangentSpace I y) :
      R y ((q i y).toContinuousLinearEquiv g v) = (q j y).toContinuousLinearEquiv g v := by
    let : ∀ z : M, NormedAddCommGroup (TangentSpace I z) := metricTangentNormedAddCommGroup g
    let : ∀ z : M, InnerProductSpace ℝ (TangentSpace I z) := metricTangentInnerProductSpace g
    have hh : C.MatchesCoframes q := hmatch
    change spinCTangentIsometry (C.transition i j y) (q i y v) = q j y v
    rw [hh i j y hy]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hfund (u : EuclideanSpace ℝ (Fin 4)) :
      mvfderiv I R x X u + leviCivitaCartanForm g (q j) x X (R x u) =
        R x (leviCivitaCartanForm g (q i) x X u) := by
    let Z : ∀ y, TangentSpace I y := fun y => ((q i y).toContinuousLinearEquiv g).symm u
    have hqi (v : EuclideanSpace ℝ (Fin 4)) :=
      ((hq i v).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx.1)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hqj (v : EuclideanSpace ℝ (Fin 4)) :=
      ((hq j v).contMDiffAt ((C.isOpen_baseSet j).mem_nhds hx.2)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hZ : MDifferentiableAt I I.tangent (fun y => (⟨y, Z y⟩ : TangentBundle I M)) x :=
      (hqi u).mdifferentiableAt (by simp)
    have heq : (fun y => R y u) =ᶠ[𝓝 x] (fun y => (q j y).toContinuousLinearEquiv g (Z y)) := by
      filter_upwards [hnhds] with y hy
      simpa only [Z, ContinuousLinearEquiv.apply_symm_apply] using hm y hy (Z y)
    have hd : mvfderiv I (fun y => (q j y).toContinuousLinearEquiv g (Z y)) x X =
        mvfderiv I R x X u := by
      have hd' : mvfderiv I (fun y => (q j y).toContinuousLinearEquiv g (Z y)) x =
          mvfderiv I (fun y => R y u) x := by
        unfold mvfderiv
        rw [heq.mfderiv_eq]
        rfl
      rw [hd', hR.mvfderiv_clm_apply (mdifferentiableAt_const (c := u))]
      simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hj := leviCivitaCartanForm_covariantDerivative g (q j) hqj hZ X
    have hi := leviCivitaCartanForm_apply g (q i) hqi X u
    have hh := hm x hx (LeviCivita g Z x X)
    have hpoint : R x u = (q j x).toContinuousLinearEquiv g (Z x) := heq.self_of_nhds
    rw [hd, ← hpoint] at hj
    rw [← hi] at hh
    exact hj.symm.trans hh.symm
  apply ContinuousLinearMap.ext
  intro v
  have h := hfund (spinCTangentCLM ((C.transition i j x)⁻¹) v)
  have hinv : R x (spinCTangentCLM ((C.transition i j x)⁻¹) v) = v := by
    change spinCTangentIsometry (C.transition i j x) (spinCTangentIsometry ((C.transition i j x)⁻¹) v) = v
    rw [map_inv]
    exact (spinCTangentIsometry (C.transition i j x)).apply_symm_apply v
  rw [hinv] at h
  change leviCivitaCartanForm g (q j) x X v =
    R x (leviCivitaCartanForm g (q i) x X (spinCTangentCLM ((C.transition i j x)⁻¹) v)) -
      mvfderiv I R x X (spinCTangentCLM ((C.transition i j x)⁻¹) v)
  exact eq_sub_of_add_eq' h

variable [T2Space M] [BoundarylessManifold I M]

/-- Genuine spin-c connection coefficients with the tangent component
produced by Levi–Civita. Only the unitary determinant connection data are
supplied separately; no global determinant square root is used. -/
def leviCivitaSpinCConnectionForms
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ι → ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (hαimag : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x, star (α i x X) = -α i x X)
    (hαoverlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
      α j x X = α i x X - (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X) :
    SpinCConnectionForms4 C where
  tangentForm i := leviCivitaCartanForm g (q i)
  determinantForm := α
  tangent_skew i x hx X := leviCivitaCartanForm_skew g (q i)
    (fun u => ((hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).of_le (by simp)) X
  determinant_imaginary := hαimag
  tangent_overlap := leviCivitaCartanForm_overlap g q hmatch hq
  determinant_overlap := hαoverlap

/-- Local smoothness of the geometric frame and determinant components
produces the existing regularity contract for the actual LC spin-c connection. -/
theorem leviCivitaSpinCConnectionForms_regularity
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ι → ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (hαimag : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x, star (α i x X) = -α i x X)
    (hαoverlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
      α j x X = α i x X - (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X)
    (hαsmooth : ∀ (i : ι) (a : Fin 4), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => α i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
      (C.baseSet i)) :
    SpinCFrameRegularity4 (leviCivitaSpinCConnectionForms g q hmatch hq α hαimag hαoverlap) g q where
  frame_smooth i a := hq i (EuclideanSpace.single a 1)
  tangent_smooth i a _x hx :=
    (contMDiffAt_leviCivitaCartanForm_vector g (q i) (C.isOpen_baseSet i) (hq i) hx
      ((hq i (EuclideanSpace.single a 1)).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))).contMDiffWithinAt
  determinant_smooth := hαsmooth

end Cocycle
end
end IndexTheory.Index.Spin4
