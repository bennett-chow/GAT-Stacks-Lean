import SlotCancellation
import IndexTheory.Geometry.AngularNumeratorOneDerivative

/-! The torsion-free and curvature identities remove the symmetric derivatives
from the alternating sum. Uses the centered-coordinate identities from
IndexTheory.Geometry.AngularNumeratorOneDerivative. -/
set_option maxHeartbeats 2000000
noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.EvenRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

private local instance : NormedAddCommGroup (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedSpace ℝ (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)

private theorem sphere_projection_covariant_symmetric
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U W : SFiber) :
    let F := projectionChart g p
    let z := extChartAt SModel p p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    fderiv ℝ (fun y => fderiv ℝ F y W) z U + C z U (fderiv ℝ F z W) =
      fderiv ℝ (fun y => fderiv ℝ F y U) z W + C z W (fderiv ℝ F z U) := by
  intro F z C
  have hF := (contDiffAt_projectionChart_and_tautologicalSectionChart g p).1
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hsym := hF.isSymmSndFDerivAt (by simp) U W
  have he (V R : SFiber) : fderiv ℝ (fun y => fderiv ℝ F y V) z R =
      fderiv ℝ (fderiv ℝ F) z R V := by
    exact congrArg (fun L : SFiber →L[ℝ] E => L R)
      (((ContinuousLinearMap.apply ℝ E V).hasFDerivAt.comp z hd.hasFDerivAt).fderiv)
  rw [he W U, he U W]
  rw [hsym]
  congr 1
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  change leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z U) (fderiv ℝ F z W) =
    leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z W) (fderiv ℝ F z U)
  rw [hFz, leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p)),
    leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p))]
  exact chartChristoffelContraction_symm g (base p) _ _ _

private theorem sphere_curvature_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U W : SFiber) :
    let z := extChartAt SModel p p
    let F := projectionChart g p
    let η := tautologicalCovariantDerivativeChart g p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    (fderiv ℝ (fun y => η y W) z U + C z U (η z W)) -
      (fderiv ℝ (fun y => η y U) z W + C z W (η z U)) =
      riemannOp (cov := LeviCivita g) (base p)
        (mfderiv SModel I (projection g) p U) (mfderiv SModel I (projection g) p W) (vec p) := by
  intro z F η C
  have h := tautologicalCovariantDerivativeChart_curvature g p U W
  have hh : (fderiv ℝ (fun y => η y W) z U + C z U (η z W)) -
      (fderiv ℝ (fun y => η y U) z W + C z W (η z U)) =
      connectionFormExteriorDerivative C η z U W := by
    change (_ + _) - (_ + _) = _ - _ + _ - _
    abel
  rw [hh]
  simp only [centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply,
    centeredChartTangentEquiv_symm_apply] at h
  exact h

open Equiv Equiv.Perm

variable {n : ℕ}

def values (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (i : Fin (n+1)) : E :=
  chartSlot k g p (fun a => X a.succ) i (extChartAt SModel p p)

def slotDerivative (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (i : Fin (n+1)) : E :=
  let z := extChartAt SModel p p
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) (projectionChart g p)
  fderiv ℝ (chartSlot k g p (fun a => X a.succ) i) z (X 0) + C z (X 0) (values k g p X i)

def skewSlot (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (j : Fin n) : E :=
  if j.val < 2*k then 0 else
    riemannOp (cov := LeviCivita g) (base p)
      (mfderiv SModel I (projection g) p (X 0))
      (mfderiv SModel I (projection g) p (X j.succ)) (vec p)

/-- The alternating derivative of dq is zero. The alternating derivative of
the tautological covariant derivative is the curvature acting on u. -/
theorem slot_skew (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (j : Fin n) :
    slotDerivative k g p X j.succ -
      slotDerivative k g p (X ∘ swap 0 j.succ) j.succ = skewSlot k g p X j := by
  let z := extChartAt SModel p p
  let F := projectionChart g p
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
  let W : SFiber → SFiber → E := fun y v =>
    if j.val < 2*k then fderiv ℝ F y v else tautologicalCovariantDerivativeChart g p y v
  have hf (V : Fin (n+1) → SFiber) : slotDerivative k g p V j.succ =
      fderiv ℝ (fun y => W y (V j.succ)) z (V 0) + C z (V 0) (W z (V j.succ)) := rfl
  rw [hf, hf]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  by_cases h : j.val < 2*k
  · simp only [W, h, ↓reduceIte, skewSlot]
    exact sub_eq_zero.mpr (sphere_projection_covariant_symmetric g p _ _)
  · simp only [W, h, ↓reduceIte, skewSlot]
    exact sphere_curvature_center g p _ _

theorem alternating_slot (k : ℕ) (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) (j : Fin n)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ) :
    2 * (∑ τ : Perm (Fin (n+1)), sign τ • A (Function.update (values k g p (X ∘ τ))
      j.succ (slotDerivative k g p (X ∘ τ) j.succ))) =
    ∑ τ : Perm (Fin (n+1)), sign τ • A (Function.update (values k g p (X ∘ τ))
      j.succ (skewSlot k g p (X ∘ τ) j)) := by
  have h (τ : Perm (Fin (n+1))) (i : Fin (n+1)) (hi : i ≠ j.succ) :
      values k g p (X ∘ (τ * swap 0 j.succ : Perm (Fin (n+1)))) i =
      values k g p (X ∘ τ) i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [values,chartSlot,Fin.cons_succ,Function.comp_apply,Equiv.Perm.coe_mul,
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) hi]
  rw [alt_slot A (fun τ => values k g p (X ∘ τ)) j.succ (Fin.succ_ne_zero j) h
    (fun τ => slotDerivative k g p (X ∘ τ) j.succ)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [← slot_skew]
  rfl

/-- Terms where the base tensor or the tautological vector was differentiated. -/
def tensorAndVector (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) : ℝ :=
  let z := extChartAt SModel p p
  let A := pairedVolume g o 1 k
  let N := (totalNabla0SFun (n+1) (LeviCivita g) A (base p)).curryLeft
    (fderiv ℝ (projectionChart g p) z (X 0))
  let W := values k g p X
  N W + A (base p) (Function.update W 0 (tautologicalCovariantDerivativeChart g p z (X 0)))

/-- Sum over all the differentiated vector slots other than the first. -/
def curvatureSlots (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) : ℝ :=
  ∑ j : Fin n, pairedVolume g o 1 k (base p)
    (Function.update (values (E := E) k g p X) j.succ (skewSlot (E := E) k g p X j))

theorem product_split (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) :
    productRule k g o p (X 0) (fun i => X i.succ) =
      tensorAndVector k g o p X +
      ∑ j : Fin n, pairedVolume g o 1 k (base p)
        (Function.update (values (E := E) k g p X) j.succ (slotDerivative (E := E) k g p X j.succ)) := by
  let A := pairedVolume g o 1 k
  let z := extChartAt SModel p p
  let N := (totalNabla0SFun (n+1) (LeviCivita g) A (base p)).curryLeft
    (fderiv ℝ (projectionChart g p) z (X 0))
  change N (values (E := E) k g p X) + (∑ i, A (base p)
    (Function.update (values (E := E) k g p X) i (slotDerivative (E := E) k g p X i))) = _
  rw [Fin.sum_univ_succ, ← add_assoc]
  have hs : slotDerivative k g p X 0 =
      tautologicalCovariantDerivativeChart g p z (X 0) := by
    exact (congrArg (fun L => L (X 0))
      (tautologicalCovariantDerivativeChart_eventuallyEq g p).self_of_nhds).symm
  rw [hs]
  rfl

/-- All second derivatives of the projection cancel. The derivatives of θ
contribute curvature acting on u with coefficient one half before alternating. -/
theorem derivative_skew [NeZero n] (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) :
    DifferentialForm.exteriorDerivative (numerator k g o) p X =
    (1 / (2^k : ℝ)) * ((∑ τ : Perm (Fin (n+1)), sign τ • tensorAndVector k g o p (X ∘ τ)) +
      (∑ τ : Perm (Fin (n+1)), sign τ • curvatureSlots k g o p (X ∘ τ))/2) := by
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ :=
    pairedVolume g o 1 k (base p)
  have he (τ : Perm (Fin (n+1))) :
      productRule k g o p (X (τ 0)) (fun j => X (τ j.succ)) =
      tensorAndVector k g o p (X ∘ τ) + ∑ j : Fin n,
        A (Function.update (values k g p (X ∘ τ)) j.succ
          (slotDerivative k g p (X ∘ τ) j.succ)) :=
    product_split k g o p (X ∘ τ)
  rw [numerator_alt]
  simp only [he, smul_add, Finset.sum_add_distrib, curvatureSlots, Finset.smul_sum]
  refine congrArg (fun a : ℝ => (1 / (2^k : ℝ)) *
    ((∑ τ : Perm (Fin (n+1)), sign τ • tensorAndVector k g o p (X ∘ τ)) + a)) ?_
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact alternating_slot k g p X j A

end IndexTheory.EvenRank
