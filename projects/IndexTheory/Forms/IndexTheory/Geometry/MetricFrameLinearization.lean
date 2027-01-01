import IndexTheory.Geometry.MetricFrameCoordinates
import DifferentialGeometry.Topology.VectorField.IndexLinearization
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Differentiating the actual orthonormal components at a zero -/
noncomputable section
open Bundle Manifold Set Module Filter
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.MetricUnitTangent
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffAt_extend_of_contMDiffAt
    (U : TopologicalSpace.Opens E) (f : U → F) (d : E → F) (a : U)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f a) :
    ContDiffAt ℝ ∞ (Function.extend (Subtype.val : U → E) f d) a.val := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply (contMDiffAt_subtype_iff (x := a)).mp
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    ((Function.extend (Subtype.val : U → E) f d) ∘ Subtype.val) a
  rw [Function.extend_comp Subtype.val_injective]
  exact hf

private theorem fderiv_extend_eq_mfderiv
    (U : TopologicalSpace.Opens E) (f : U → F) (d : E → F) (a : U)
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f a) :
    fderiv ℝ (Function.extend (Subtype.val : U → E) f d) a.val =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f a := by
  have he := contDiffAt_extend_of_contMDiffAt U f d a hf
  have h := mfderiv_comp a (he.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [Function.extend_comp Subtype.val_injective,mfderiv_subtype_val] at h
  erw [mfderiv_eq_fderiv] at h
  ext v
  exact congrArg (fun L : E →L[ℝ] F => L v) h.symm

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- At a zero of the actual vector field, differentiating its smooth frame
reconstruction has no derivative-of-frame term. This identifies the derivative
of the canonical component function with the intrinsic linearization. -/
theorem frameCoordinates_fderiv_at_zero
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens E)
    (q : ContMDiffMap 𝓘(ℝ,E) I U M ∞)
    (b : (y : U) → Basis (Fin n) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i=j then 1 else 0)
    (hs : ∀ i, ContMDiff 𝓘(ℝ,E) I.tangent ∞
      (fun y => (⟨q y,b y i⟩ : TangentBundle I M)))
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle I M)))
    (a : U) (hz : V (q a) = 0) :
    (∑ i, (PiLp.proj 2 (fun _ : Fin n => ℝ) i).smulRight (M₂ := F) (b a i : F)) ∘L
      fderiv ℝ (Function.extend (Subtype.val : U → E)
        (frameCoordinates b (fun y => V (q y))) (fun _ => 0)) a.val =
      VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz ∘L
        mfderiv 𝓘(ℝ,E) I q a := by
  let T := trivializationAt F (TangentSpace I) (q a)
  let c := frameCoordinates b (fun y => V (q y))
  let f : E → EuclideanSpace ℝ (Fin n) :=
    Function.extend (Subtype.val : U → E) c (fun _ => 0)
  let e (i : Fin n) (y : U) : F := (T ⟨q y,b y i⟩).2
  let e' (i : Fin n) : E → F := Function.extend (Subtype.val : U → E) (e i) (fun _ => 0)
  let w (y : U) : F := (T ⟨q y,V (q y)⟩).2
  let w' : E → F := Function.extend (Subtype.val : U → E) w (fun _ => 0)
  have hc := contMDiff_frameCoordinates g q b hb hs (fun y => V (q y)) (hV.comp q.contMDiff)
  have hf := contDiffAt_extend_of_contMDiffAt U c (fun _ => 0) a (hc a)
  have he (i : Fin n) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (e i) a :=
    (contMDiffAt_totalSpace.mp (hs i a)).2
  have he' (i : Fin n) : ContDiffAt ℝ ∞ (e' i) a.val :=
    contDiffAt_extend_of_contMDiffAt U (e i) (fun _ => 0) a (he i)
  have hw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ w a :=
    (contMDiffAt_totalSpace.mp ((hV.comp q.contMDiff) a)).2
  let B (y : E) : EuclideanSpace ℝ (Fin n) →L[ℝ] F :=
    ∑ i, (PiLp.proj 2 (fun _ : Fin n => ℝ) i).smulRight (e' i y)
  have hB : DifferentiableAt ℝ B a.val :=
    (ContDiffAt.sum (fun i _ => contDiffAt_const.smulRight (he' i))).differentiableAt (by simp)
  have hc0 : f a.val = 0 := by
    rw [show f a.val = c a from congrFun (Function.extend_comp Subtype.val_injective c (fun _ => 0)) a]
    simp [c,frameCoordinates,hz]
  have hwB : w' =ᶠ[𝓝 a.val] (fun y => B y (f y)) := by
    filter_upwards [U.isOpen.mem_nhds a.property] with y hy
    let z : U := ⟨y,hy⟩
    have hwz := congrFun (Function.extend_comp Subtype.val_injective w (fun _ => 0)) z
    have hcz := congrFun (Function.extend_comp Subtype.val_injective c (fun _ => 0)) z
    have hez (i : Fin n) := congrFun (Function.extend_comp Subtype.val_injective (e i) (fun _ => 0)) z
    change w' y = B y (f y)
    rw [show w' y = w z from hwz,show f y = c z from hcz]
    simp only [B,sum_apply,ContinuousLinearMap.smulRight_apply]
    simp only [show ∀ i, e' i y = e i z from hez]
    change (T ⟨q z,V (q z)⟩).2 = ∑ i, c z i • (T ⟨q z,b z i⟩).2
    simp only [T,TangentBundle.trivializationAt_apply]
    rw [← sum_frameCoordinates b (fun y => V (q y)) z]
    change (tangentCoordChange I (q z) (q a) (q z))
      (∑ i, c z i • (b z i : F)) = ∑ i, c z i • (tangentCoordChange I (q z) (q a) (q z)) (b z i : F)
    calc
      _ = ∑ i, (tangentCoordChange I (q z) (q a) (q z)) (c z i • (b z i : F)) :=
        map_sum (tangentCoordChange I (q z) (q a) (q z)) _ _
      _ = _ := Finset.sum_congr rfl (fun i _ => map_smul (tangentCoordChange I (q z) (q a) (q z)) (c z i) (b z i : F))
  have hde : fderiv ℝ w' a.val = B a.val ∘L fderiv ℝ f a.val := by
    rw [hwB.fderiv_eq,fderiv_clm_apply hB (hf.differentiableAt (by simp))]
    change B a.val ∘L fderiv ℝ f a.val + (fderiv ℝ B a.val).flip (f a.val) = _
    rw [hc0,map_zero,add_zero]
  have hBa : B a.val = ∑ i, (PiLp.proj 2 (fun _ : Fin n => ℝ) i).smulRight (M₂ := F) (b a i : F) := by
    apply Finset.sum_congr rfl
    intro i hi
    have heqa : e' i a.val = e i a := congrFun
      (Function.extend_comp Subtype.val_injective (e i) (fun _ => 0)) a
    rw [heqa]
    congr 1
    change tangentCoordChange I (q a) (q a) (q a) (b a i) = b a i
    exact tangentCoordChange_self (mem_extChartAt_source (q a))
  have hwder : fderiv ℝ w' a.val =
      VectorField.linearizationAtZero (hV.mdifferentiableAt (by simp)) hz ∘L
        mfderiv 𝓘(ℝ,E) I q a := by
    rw [fderiv_extend_eq_mfderiv U w (fun _ => 0) a hw,VectorField.linearizationAtZero_eq_mfderiv]
    exact mfderiv_comp a ((mdifferentiableAt_totalSpace I _).mp
      (hV.mdifferentiableAt (by simp))).2 (q.contMDiff.mdifferentiableAt (by simp))
  rw [hBa] at hde
  exact hde.symm.trans hwder

end DifferentialGeometry.MetricUnitTangent
