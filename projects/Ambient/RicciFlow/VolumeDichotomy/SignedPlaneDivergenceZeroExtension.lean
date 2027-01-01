import RicciFlow.VolumeDichotomy.SignedPlaneDivergence
import RicciFlow.VolumeDichotomy.HorizontalProjectionJet

/-! # Actual differential rule for extension by zero on a normal line

The tensor below is a genuine smooth covariant tensor. Its annihilation
hypothesis is an equality of fields on a neighborhood, rather than a prescribed
bound for its derivative. Differentiating this equality determines the mixed
normal part of its ambient covariant derivative. This is the additional term
required in passing from projected divergence to ambient divergence.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Differentiate the actual annihilation of the first normal slot. The
result includes the acceleration when `X = ν`; this term cannot be discarded
when computing the ambient divergence of an extension by zero. -/
theorem metricNabla_zeroExtension_normal_first
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν X Y : SmoothTangentField (I := I) (M := M)) (x : M)
    (hzero : ∀ᶠ y in nhds x, ∀ U : TangentSpace I y, A y ![ν y,U] = 0) :
    metricNabla0S g A x ![X x,ν x,Y x] =
      -A x ![metricCov g (fun y => ν y) x (X x),Y x] := by
  rw [metricNabla_twoTensor_moving_frame g A X ν Y x]
  have he : (fun y => A y ![ν y,Y y]) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [hzero] with y hy using hy (Y y)
  have hd : mvfderiv I (fun y => A y ![ν y,Y y]) x (X x) = 0 := by
    rw [mvfderiv_eventuallyEq_congr (X x) he, mvfderiv_const]
    rfl
  rw [hd, hzero.self_of_nhds, sub_zero, zero_sub]

/-- Differentiate the actual annihilation of the second normal slot. This
provides the full ambient divergence tested against the normal vector. -/
theorem metricNabla_zeroExtension_normal_last
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν X Y : SmoothTangentField (I := I) (M := M)) (x : M)
    (hzero : ∀ᶠ y in nhds x, ∀ U : TangentSpace I y, A y ![U,ν y] = 0) :
    metricNabla0S g A x ![X x,Y x,ν x] =
      -A x ![Y x,metricCov g (fun y => ν y) x (X x)] := by
  rw [metricNabla_twoTensor_moving_frame g A X Y ν x]
  have he : (fun y => A y ![Y y,ν y]) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [hzero] with y hy using hy (Y y)
  have hd : mvfderiv I (fun y => A y ![Y y,ν y]) x (X x) = 0 := by
    rw [mvfderiv_eventuallyEq_congr (X x) he, mvfderiv_const]
    rfl
  simp only [hd, hzero.self_of_nhds, sub_zero, zero_sub]

omit [CompleteSpace E] in
/-- Orthonormal basis formula for the actual differential divergence. -/
theorem covDiv_twoTensor_eq_sum_orthonormal
    {n : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (V : TangentSpace I x) :
    covDiv0SField g A x ![V] =
      ∑ i : Fin n, metricNabla0S g A x ![b i,b i,V] := by
  classical
  simp only [covDiv0SField, metricTraceFirstTwoField_apply]
  rw [metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b
    (fun i j => if i = j then 1 else 0)
    (metricInverseInBasis_of_orthonormal g b hON)]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · change (if i = i then (1 : ℝ) else 0) *
      metricNabla0S g A x (metricTraceInput (b i) (b i) ![V]) = _
    rw [ite_eq_left rfl,one_mul]
    congr 1
  · intro j _ hji
    change (if i = j then (1 : ℝ) else 0) * _ = 0
    rw [ite_eq_right (Ne.symm hji),zero_mul]

/-- Full ambient divergence of the zero extension: in addition to the three
horizontal contractions there is the normal-acceleration contribution. -/
theorem covDiv_zeroExtension_horizontal_split
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν V : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hb : b 0 = ν x)
    (hzero : ∀ᶠ y in nhds x, ∀ U : TangentSpace I y, A y ![ν y,U] = 0) :
    covDiv0SField g A x ![V x] =
      (∑ i : Fin 3, metricNabla0S g A x ![b i.succ,b i.succ,V x]) -
      A x ![metricCov g (fun y => ν y) x (ν x),V x] := by
  rw [covDiv_twoTensor_eq_sum_orthonormal g A x b hON (V x), Fin.sum_univ_succ,
    hb, metricNabla_zeroExtension_normal_first g A ν ν V x hzero]
  ring

/-- Ambient divergence tested on the normal is the negative contraction of
the actual zero-extended tensor with the full second fundamental form,
including the normal direction. -/
theorem covDiv_zeroExtension_normal
    {n : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (B : Fin n → SmoothTangentField (I := I) (M := M))
    (hB : ∀ i, B i x = b i)
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hzero : ∀ᶠ y in nhds x, ∀ U : TangentSpace I y, A y ![U,ν y] = 0) :
    covDiv0SField g A x ![ν x] =
      -∑ i : Fin n, A x ![b i,metricCov g (fun y => ν y) x (b i)] := by
  rw [covDiv_twoTensor_eq_sum_orthonormal g A x b hON (ν x), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [hB i] using metricNabla_zeroExtension_normal_last g A ν (B i) (B i) x hzero

end RicciFlow.VolumeDichotomy
