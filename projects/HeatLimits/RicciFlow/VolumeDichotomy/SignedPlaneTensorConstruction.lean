import RicciFlow.VolumeDichotomy.SignedPlaneTensor
import RicciFlow.VolumeDichotomy.SignedProjectedEvolution

/-! # Canonical horizontal Hodge curvature and its zero extension -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [T2Space M] in
private theorem tensor_diag_smooth
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν : SmoothTangentField (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => A x ![ν x,ν x]) := by
  intro x
  have hh := tensor0SField_eval_smooth_slots_contMDiffAt A ![ν,ν] x
  convert hh using 1
  funext y
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Apply `V ↦ V − g(V,ν)ν` in both covariant slots. Where `ν` is unit
this is pullback by the orthogonal projector. The result is a genuine smooth
tensor field, rather than a prescribed first jet. -/
def normalComplementTwoTensor
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  let α := smoothTensorInsertFirst (metricTensorField g) ν
  let β := smoothTensorInsertFirst A ν
  let γ := smoothTensorInsertFirst (Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) A) ν
  let δ := fun x => A x ![ν x,ν x]
  A - tensor0SFieldProduct ∞ α β - tensor0SFieldProduct ∞ γ α +
    tensor0SFieldSmulByFun ∞ δ
      (tensor_diag_smooth A ν)
      (tensor0SFieldProduct ∞ α α)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem twoTensor_projected_slots {x : M}
    (A : Tensor0SSpace 2 I (M := M) x) (U V N : TangentSpace I x) (a b : ℝ) :
    A ![U-a • N,V-b • N] = A ![U,V] - b*A ![U,N] - a*A ![N,V] + a*b*A ![N,N] := by
  have hu0 (S W : TangentSpace I x) : Function.update ![0,W] 0 S = ![S,W] := by
    ext k; fin_cases k <;> simp
  have hu1 (S W : TangentSpace I x) : Function.update ![S,0] 1 W = ![S,W] := by
    ext k; fin_cases k <;> simp
  have hs0 (S T W : TangentSpace I x) : A ![S-T,W] = A ![S,W]-A ![T,W] := by
    have h := A.map_update_add ![0,W] 0 S (-T)
    have hn := A.map_update_smul ![0,W] 0 (-1 : ℝ) T
    simp only [hu0,neg_one_smul] at h hn
    rw [hn] at h
    simpa only [sub_eq_add_neg] using h
  have hm0 (S W : TangentSpace I x) (c : ℝ) : A ![c • S,W] = c*A ![S,W] := by
    simpa only [hu0, smul_eq_mul] using A.map_update_smul ![0,W] 0 c S
  have hs1 (S T W : TangentSpace I x) : A ![S,T-W] = A ![S,T]-A ![S,W] := by
    have h := A.map_update_add ![S,0] 1 T (-W)
    have hn := A.map_update_smul ![S,0] 1 (-1 : ℝ) W
    simp only [hu1,neg_one_smul] at h hn
    rw [hn] at h
    simpa only [sub_eq_add_neg] using h
  have hm1 (S W : TangentSpace I x) (c : ℝ) : A ![S,c • W] = c*A ![S,W] := by
    simpa only [hu1, smul_eq_mul] using A.map_update_smul ![S,0] 1 c W
  rw [hs0,hm0,hs1,hs1,hm1,hm1]
  ring

omit [T2Space M] in
/-- Evaluation is precisely pullback by the actual orthogonal projector. -/
theorem normalComplementTwoTensor_apply
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (U V : TangentSpace I x) :
    normalComplementTwoTensor g ν A x ![U,V] =
      A x ![U - (g.inner x U (ν x)) • ν x,
        V - (g.inner x V (ν x)) • ν x] := by
  have hprod (α β : Tensor0SField (I := I) (M := M) ∞ 1) :
      tensor0SFieldProduct ∞ α β x ![U,V] = α x ![U] * β x ![V] := by
    rw [tensor0SField_product_apply]
    congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl
  have hcons (W : TangentSpace I x) : Fin.cons (ν x) ![W] = ![ν x,W] := by
    funext k; fin_cases k <;> rfl
  have hswap (W : TangentSpace I x) :
      (fun i : Fin 2 => ![ν x,W] ((Equiv.swap (0 : Fin 2) 1) i)) = ![W,ν x] := by
    funext k; fin_cases k <;> simp
  have hmetric (W : TangentSpace I x) :
      metricTensorField g x ![ν x,W] = g.inner x (ν x) W :=
    (metricTensorField_apply g x ![ν x,W]).trans (by rfl)
  unfold normalComplementTwoTensor
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
    tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    hprod, smoothTensorInsertFirst_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, hcons]
  simp only [hswap]
  rw [hmetric U,hmetric V]
  rw [twoTensor_projected_slots]
  rw [g.symm x U (ν x),g.symm x V (ν x)]
  ring

private def normalCurvatureSlots : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 2 3).trans (Equiv.swap 1 2)

/-- Actual radial curvature contraction as a smooth covariant two-tensor. -/
def normalCurvatureTensor (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  smoothTensorInsertFirst
    (smoothTensorInsertFirst
      (Tensor0SField.domDomCongr ∞ normalCurvatureSlots (metricRm04 g)) ν) ν

@[simp] theorem normalCurvatureTensor_apply (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (U V : TangentSpace I x) :
    normalCurvatureTensor g ν x ![U,V] = metricRm04 g x ![ν x,U,V,ν x] := by
  simp only [normalCurvatureTensor, smoothTensorInsertFirst_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 1
  funext k
  fin_cases k <;> simp [normalCurvatureSlots,Equiv.swap_apply_def]

private theorem metricRicci_pair_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M) (x : M)
    (U V : TangentSpace I x) :
    metricRicci g x ![U,V] = ricciTensor g x U V := by
  rw [metricRicci_apply]
  convert metricRicciAt_apply_eq_ricciTensor g x U V using 1
  congr 1
  funext k
  fin_cases k <;> rfl

/-- The basis-free three-dimensional curvature expression before extending by
zero. In ambient dimension four its horizontal restriction is the horizontal
Hodge curvature. -/
def horizontalEinsteinCurvatureTensor (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  tensor0SFieldSmulByFun ∞
    (fun x => metricScalarAt g x / 2 - metricRicci g x ![ν x,ν x])
    (((metricScalar_smooth g).div_const 2).sub (tensor_diag_smooth (metricRicci g) ν))
    (metricTensorField g) - metricRicci g + normalCurvatureTensor g ν

@[simp] theorem horizontalEinsteinCurvatureTensor_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (U V : TangentSpace I x) :
    horizontalEinsteinCurvatureTensor g ν x ![U,V] =
      (metricScalarAt g x / 2 - ricciTensor g x (ν x) (ν x)) * g.inner x U V -
      ricciTensor g x U V + metricRm04 g x ![ν x,U,V,ν x] := by
  simp only [horizontalEinsteinCurvatureTensor, ContMDiffSection.coe_add,
    ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.sub_apply, tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul, metricTensorField_apply, normalCurvatureTensor_apply, metricRicci_pair_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- In ambient dimension four, the actual horizontal Hodge curvature extended
by zero on the normal line. Use a smooth representative of the potential unit
normal on its regular locus. -/
def signedPlaneTensor (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  normalComplementTwoTensor g ν (horizontalEinsteinCurvatureTensor g ν)

/-- The constructed field has the canonical basis-free zero-extension formula. -/
theorem signedPlaneTensor_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (U V : TangentSpace I x) :
    let PU := U - (g.inner x U (ν x)) • ν x
    let PV := V - (g.inner x V (ν x)) • ν x
    signedPlaneTensor g ν x ![U,V] =
      (metricScalarAt g x / 2 - ricciTensor g x (ν x) (ν x)) * g.inner x PU PV -
      ricciTensor g x PU PV + metricRm04 g x ![ν x,PU,PV,ν x] := by
  rw [signedPlaneTensor, normalComplementTwoTensor_apply,
    horizontalEinsteinCurvatureTensor_apply]

omit [T2Space M] in
/-- For a unit normal the constructed extension really kills its first normal slot. -/
theorem normalComplementTwoTensor_normal_first
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (V : TangentSpace I x) :
    normalComplementTwoTensor g ν A x ![ν x,V] = 0 := by
  rw [normalComplementTwoTensor_apply,hν,one_smul,sub_self]
  exact (A x).map_coord_zero (0 : Fin 2) rfl

omit [T2Space M] in
/-- For a unit normal the constructed extension really kills its second normal slot. -/
theorem normalComplementTwoTensor_normal_last
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (V : TangentSpace I x) :
    normalComplementTwoTensor g ν A x ![V,ν x] = 0 := by
  rw [normalComplementTwoTensor_apply,hν,one_smul,sub_self]
  exact (A x).map_coord_zero (1 : Fin 2) rfl

/-- The constructed tensor has precisely the actual horizontal Hodge matrix
in every adapted orthonormal four-frame. -/
theorem signedPlaneTensor_eq_horizontalHodgeMatrix [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = ν x) (i j : Fin 3) :
    signedPlaneTensor g ν x ![b i.succ,b j.succ] =
      pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j := by
  have hi : g.inner x (b i.succ) (ν x) = 0 := by rw [← hb,hON]; simp
  have hj : g.inner x (b j.succ) (ν x) = 0 := by rw [← hb,hON]; simp
  rw [signedPlaneTensor,normalComplementTwoTensor_apply,hi,hj,zero_smul,sub_zero,sub_zero,
    horizontalEinsteinCurvatureTensor_apply,← hb,hON,
    pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hON i j]
  simp only [Fin.succ_inj]

/-- Exact ambient divergence splitting for the constructed actual horizontal
Hodge tensor. The acceleration term remains present explicitly. -/
theorem covDiv_signedPlaneTensor_horizontal_split
    (g : SmoothRiemannianMetric I M)
    (ν V : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = ν x)
    (hν : ∀ᶠ y in nhds x, g.inner y (ν y) (ν y) = 1) :
    covDiv0SField g (signedPlaneTensor g ν) x ![V x] =
      (∑ i : Fin 3, metricNabla0S g (signedPlaneTensor g ν) x ![b i.succ,b i.succ,V x]) -
      signedPlaneTensor g ν x ![metricCov g (fun y => ν y) x (ν x),V x] := by
  apply covDiv_zeroExtension_horizontal_split g (signedPlaneTensor g ν) ν V x b hON hb
  filter_upwards [hν] with y hy
  intro U
  exact normalComplementTwoTensor_normal_first g ν (horizontalEinsteinCurvatureTensor g ν) y hy U

/-- Exact first covariant derivative of the actual projected two-tensor on
horizontal test fields. Differentiating the projection contributes the two
mixed components coupled to the true derivative of the normal. -/
theorem metricNabla_normalComplementTwoTensor_horizontal
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν X U V : SmoothTangentField (I := I) (M := M)) (x : M)
    (hU : (fun y => g.inner y (U y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hV : (fun y => g.inner y (V y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    let N := metricCov g (fun y => ν y) x (X x)
    metricNabla0S g (normalComplementTwoTensor g ν A) x ![X x,U x,V x] =
      metricNabla0S g A x ![X x,U x,V x] -
      g.inner x (U x) N * A x ![ν x,V x] -
      g.inner x (V x) N * A x ![U x,ν x] := by
  dsimp only
  have he : (fun y => normalComplementTwoTensor g ν A y ![U y,V y]) =ᶠ[nhds x]
      (fun y => A y ![U y,V y]) := by
    filter_upwards [hU,hV] with y hu hv
    simp only [normalComplementTwoTensor_apply,hu,hv,zero_smul,sub_zero]
  have h1 : normalComplementTwoTensor g ν A x
      ![metricCov g (fun y => U y) x (X x),V x] =
      A x ![metricCov g (fun y => U y) x (X x),V x] -
        g.inner x (metricCov g (fun y => U y) x (X x)) (ν x) * A x ![ν x,V x] := by
    rw [normalComplementTwoTensor_apply,twoTensor_projected_slots]
    simp only [hV.self_of_nhds,zero_mul,mul_zero,sub_zero,add_zero]
  have h2 : normalComplementTwoTensor g ν A x
      ![U x,metricCov g (fun y => V y) x (X x)] =
      A x ![U x,metricCov g (fun y => V y) x (X x)] -
        g.inner x (metricCov g (fun y => V y) x (X x)) (ν x) * A x ![U x,ν x] := by
    rw [normalComplementTwoTensor_apply,twoTensor_projected_slots]
    simp only [hU.self_of_nhds,zero_mul,sub_zero,add_zero]
  rw [metricNabla_twoTensor_moving_frame g (normalComplementTwoTensor g ν A) X U V x,
    mvfderiv_eventuallyEq_congr (X x) he,h1,h2,
    metricNabla_twoTensor_moving_frame g A X U V x,
    horizontal_connection_normal_component g ν U x (X x) hU,
    horizontal_connection_normal_component g ν V x (X x) hV]
  ring

end RicciFlow.VolumeDichotomy
